"""Read directional trees from the original hints, never recomputing the row sums."""
from pathlib import Path
from fractions import Fraction as F
import gzip, hashlib, lzma, json, tarfile, argparse, struct
from io import BytesIO
from archive733 import root,rat

S=16384
A,B,C=(S,0,0),(0,S,0),(0,0,S)
zero=(0,0,0)
def neg(a):return tuple(-x for x in a)
def canon(a):return neg(a) if a<zero else a
def mid(a,b):
    assert all((x+y)%2==0 for x,y in zip(a,b))
    return tuple((x+y)//2 for x,y in zip(a,b))
def key(a,b):return (canon(a),)*2 if a==b else tuple(sorted((a,b)))
def dirs():return [(A,b,c) for b in [B,neg(B)] for c in [neg(C),C]]
def grid(a):return '!['+','.join(map(str,a))+']'

class Leaf:
    def __init__(self,fp,log,cuts):
        self.fp=fp
        self.mode=self.byte()
        assert self.mode in (0,1)
        self.cuts=[tuple(map(int,l.split())) for l in cuts.splitlines()]
        self.codes=[]
        self.cells=[]
        self.memo={}
        self.alpha={}
        self.n=0
        rows=log.splitlines()
        self.data=rows[1+9*int(rows[0].split()[1]):]
        if not self.mode:
            for v in (A,B,C):
                if self.read(v,v) is None:raise ValueError("missing diagonal")
        self.trees=[]
        for a,b,c in dirs():
            pairs=None if self.mode else (self.read(a,b),self.read(b,c),self.read(c,a))
            self.trees.append(self.walk(a,b,c,pairs))
        assert self.n==len(self.data) and len(self.codes)==len(self.cuts)
    def byte(self):return self.fp.read(1)[0]
    def read(self,a,b):
        t=key(a,b)
        if self.mode:
            if t in self.memo:return self.memo[t]
            a,b=t
        if a==b:
            j=self.byte() if self.mode else 0
            assert 0<=j<=8
            self.alpha[canon(a)]=F(1,2**j) if j else F(0)
        k=self.byte()
        if not k:
            assert not self.mode and a!=b
            return None
        assert k in (1,2,3,4,5,6,8)
        v=[self.fp.read(k) for _ in range(3)]
        v=[struct.unpack('<d',u)[0] if k==8 else (int.from_bytes(u,'little')-2**(8*k-1))*2.**(6-8*k) for u in v]
        data=list(map(float,self.data[self.n].split()))
        assert data[:6]==[x/S for x in a+b] and data[6:9]==v,(a,b,v,data)
        assert max(map(abs,v))<=20
        L=self.alpha[canon(a)]*self.alpha[canon(b)]
        assert data[9]==(L if a==b else -L/2)
        i=self.n
        self.memo[t]=i
        self.n+=1
        return i
    def walk(self,a,b,c,pairs):
        if self.mode:
            op=self.byte()
            if op==4:
                i=len(self.codes)
                self.codes.extend([self.byte(),self.byte()])
                return ('drop',i,i+1,a,b,c)
            assert 0<=op<=3
        else:
            bad=[(sum((x-y)**2 for x,y in zip(v,w)),-j) for j,(v,w) in enumerate([(a,b),(b,c),(c,a)]) if pairs[j] is None]
            op=1-max(bad)[1] if bad else 0
        if not op:
            if self.mode:
                ids=tuple(self.read(v,w) for v,w in ((a,a),(b,b),(c,c),(a,b),(b,c),(c,a)))
            else:ids=tuple(self.memo[key(v,v)] for v in (a,b,c))+pairs
            alpha=tuple(self.alpha[canon(v)] for v in (a,b,c))
            signs=tuple(-1 if min(v[k] for v in (a,b,c))<0 else 1 for k in (1,2))
            assert all(v[0]+signs[0]*v[1]+signs[1]*v[2]==S for v in (a,b,c))
            self.cells.append((ids,alpha,signs,(a,b,c)))
            return ('keep',len(self.cells)-1)
        for _ in range(op-1):
            a,b,c=b,c,a
            if not self.mode:pairs=pairs[1:]+pairs[:1]
        d=mid(a,b)
        l=r=None
        if not self.mode:
            if self.read(d,d) is None:raise ValueError("missing midpoint")
            da,db,dc=[self.read(d,t) for t in (a,b,c)]
            l=(da,pairs[2],dc)
            r=(db,pairs[1],dc)
        return ('branch',op,self.walk(d,a,c,l),self.walk(d,b,c,r))
    def items(self):
        return dict(mode=self.mode,codes=self.codes,trees=self.trees,cells=self.cells)

def read_block(path,hints,shard):
    plan=json.loads((root/'witnesses/compact733/cone.json').read_text())['blocks'][shard]
    with hints.open('rb') as f:
        f.seek(plan['offset'])
        raw=lzma.decompress(f.read(plan['size']))
    assert hashlib.sha256(raw).hexdigest()==plan['sha256']
    fp=BytesIO(raw)
    with tarfile.open(fileobj=BytesIO(gzip.decompress(path.read_bytes()))) as f:
        for i in range(plan['first'],plan['last']+1):
            yield i,Leaf(fp,f.extractfile(f'./{i}.log').read().decode(),f.extractfile(f'./{i}.cuts').read().decode())
    assert not fp.read(1)

def ledger_source(leaf,old,conditional=False,standalone=False):
    body=['def ledger : Ledger := ⟨#'+str(leaf.codes)+',#'+str(list(map(list,leaf.cuts)))+'⟩']
    parts=[]
    if conditional:body+=['section']
    for j in range(0,len(leaf.cuts),32):
        xs=['Sphere.Numerics.cut '+' '.join(f'({v})' for v in r) for r in leaf.cuts[j:j+32]]
        paths=['']*len(xs)
        m=1
        while len(xs)>1:
            for i in range(len(paths)):
                if len(xs)%2 and i//m==len(xs)-1:continue
                paths[i]=('.1' if (i//m)%2==0 else '.2')+paths[i]
            xs=['('+' && '.join(xs[k:k+2])+')' for k in range(0,len(xs),2)]
            m*=2
        if conditional:
            body+=[f'variable (test{j} : {xs[0]} = true)',f'include test{j}']
        if standalone:
            body.append(f"theorem {old}.test{j} : {xs[0]} = true := by decide +kernel")
        for path in paths:
            e=f'test{j}' if conditional else f'{old}.test{j}'
            for u in path.split('.')[1:]:e=f'(Bool.and_eq_true_iff.mp {e}).{u}'
            parts.append(e)
    body+=['theorem ledgerGood : ledger.Good := by','  apply Ledger.checked']
    for e in parts:body+=['  refine Ledger.cons '+e+' ?_']
    body+=['  rfl']
    if conditional:body+=['end']
    return '\n'.join(body)+'\n'

def route_source(leaf,conditional=False):
    """Lean declarations inside the leaf namespace, after the column and cut tables."""
    body=[]
    if conditional:
        body.append('section')
        for j in range(leaf.n):
            body.append(f'variable (sample{j}Bound : Bound table sample{j}Data)')
    for n,(ids,alpha,signs,vertices) in enumerate(leaf.cells):
        data=[]
        proofs=[]
        for i,j in enumerate(ids):
            rev=i<3 and vertices[i]<zero
            data.append(f'sample{j}Data'+('.flip' if rev else ''))
            proofs.append(f'sample{j}Bound'+('.flip' if rev else ''))
        vals=data+list(map(rat,alpha))+list(map(str,signs))
        body.append(f'def cell{n} : Cell := ⟨'+','.join(vals)+'⟩')
        if not conditional:
            body.append(f'theorem cell{n}Proved : Cell.Proved table cell{n} :=\n  ⟨by decide +kernel,'+','.join(proofs)+'⟩')
        else:
            body.append(f'-- '+' '.join(proofs))
    checks=[]
    def render(t,a,b,c):
        if t[0]=='drop':
            _,ip,im,x,y,z=t
            assert (a,b,c)==(x,y,z)
            checks.append(f'(h{ip} : reject ledger {ip} {im} {grid(a)} {grid(b)} {grid(c)} = true)')
            return f'(.drop {ip} {im} h{ip})'
        if t[0]=='keep':
            n=t[1]
            assert leaf.cells[n][-1]==(a,b,c)
            return f'(.keep (c:=cell{n}) cell{n}Proved (by decide +kernel))'
        _,op,l,r=t
        for _ in range(op-1):a,b,c=b,c,a
        d=mid(a,b)
        branch=f'(.branch {grid(d)} (by decide +kernel)\n  {render(l,d,a,c)}\n  {render(r,d,b,c)})'
        return '(.turn '*(op-1)+branch+')'*(op-1)
    pp=[render(t,*xyz) for t,xyz in zip(leaf.trees,dirs())]
    if conditional:
        assumptions=[line for line in body if line.startswith('-- ')]
        body=[line for line in body if not line.startswith('-- ')]
        body.extend(f'include sample{j}Bound' for j in range(leaf.n))
    body.append('theorem quad (reject : Ledger → CutOK)\n    '+'\n    '.join(checks)+' : Quad table (reject ledger) := by')
    if conditional:
        for n,row in enumerate(assumptions):
            body.append(f'  have cell{n}Proved : Cell.Proved table cell{n} := ⟨by decide +kernel,'+','.join(row[3:].split())+'⟩')
    body.append('  exact ⟨'+',\n  '.join(pp)+'⟩')
    if conditional:body.append('end')
    return '\n'.join(body)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('hints',type=Path)
    p.add_argument('shard',type=int)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    old=keep=drop=0
    for i,b in read_block(args.input,args.hints,args.shard):
        old+=not b.mode
        keep+=len(b.cells)
        drop+=len(b.codes)//2
        (args.out/f'{i}.json').write_text(json.dumps(b.items(),default=str))
    print('legacy leaves',old,'cells',keep,'exclusions',drop)
