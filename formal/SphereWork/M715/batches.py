"""Generate Lean submissions for a fixed M715 plan. No numerical search."""
import argparse
import json
import re
import tarfile
from pathlib import Path
import zstandard
from offline import SEVEN, PARTS, digest


def pack(xs):
    return '⟨'+','.join(map(str,xs))+'⟩'


def box(bs):
    return '!['+','.join(pack(z) for z in bs)+']'


def vec(xs):
    return '!['+','.join(map(str,xs))+']'


def boolean(b):
    return 'true' if b else 'false'


def nums(xs):
    return ' '.join(f'({x})' for x in xs)


class Proof:
    def __init__(self, directory):
        self.directory=directory
        self.plan=[]
        self.ledger={}
        self.fresh()
        cpp=(SEVEN/'M715.cpp').read_text()
        chunk=cpp.split('static constexpr int opts[][3]={',1)[1].split('};',1)[0]
        self.options=[tuple(map(int,t.split(','))) for t in re.findall(r'{([0-9,-]+)}',chunk)]
        assert len(self.options)==38

    def fresh(self):
        self.imports={'SphereWork.M715.Reuse','SphereProofs.M404','SphereWork.Shard'}
        self.body=[]
        self.facts={}

    def flush(self,name,final=False):
        if not self.body:return
        text=''.join('import '+x+'\n' for x in sorted(self.imports))
        text+='namespace Sphere.M715\nopen Sphere.Proofs Sphere.Shard Sphere.Numerics\n'
        text+='set_option maxHeartbeats 0\nset_option maxRecDepth 16384\n'
        text+='\n'.join(self.body)+'\nend Sphere.M715\n'
        if final: text+='#print axioms Sphere.M715.finished715\n'
        (self.directory/(name+'.lean')).write_text(text,encoding='utf8')
        self.plan.append(name)
        self.fresh()

    def ledger_for(self,i):
        if i not in self.ledger:
            with tarfile.open(f'inputs/{i}.tgz') as t:
                with t.extractfile('./rows') as f:
                    self.ledger[i]=f.read().splitlines()
        return self.ledger[i]

    def fact(self,i,j):
        if (i,j) in self.facts:return self.facts[i,j]
        name=f'CertM715B{i}P{j//512*512}'
        self.imports.add(name)
        n=min(32,len(self.ledger_for(i))-j//32*32)
        k=j%32
        path=[]
        while n>1:
            if k%2: path.append('right')
            elif k+1<n: path.append('left')
            n=(n+1)//2
            k//=2
        term=f'{name}.test{j%512//32*32}'
        for fn in reversed(path):
            term=f'({fn} {term})'
        self.facts[i,j]=term
        return term

    def ordinary(self,c,rows,claims):
        assert rows[0][0]=='strict' and all(a[0]=='kink' for a in rows[1:])
        d,t=rows[0][1:]
        _,one,w,tc,dc,*triples=rows[1]
        assert one==1 and w<0 and (t,d)==(tc,dc) and len(triples)==36
        assert rows[2][1:5]==[0,w,t,d]
        g,z,l=[triples[i::3] for i in range(3)]
        raw=pack([vec(g),vec(z),vec(l),d,t,w])
        checks=[]
        unused=set(range(3,len(rows)))
        for side in [1,0]:
            evidence=[]
            for a,b,y in zip(g,z,l):
                k=b if side else y
                live=a>0 and (w<=k if side else k<=w)
                if not live:
                    evidence.append('    · exact fun h j => False.elim ((by decide +kernel : ¬ ('+
                      f'(0:ℤ) < ({a}) ∧ '+(f'({w}:ℤ) ≤ ({k})' if side else f'({k}:ℤ) ≤ ({w})')+')) ⟨h,j⟩)')
                else:
                    cursor=next(i for i in sorted(unused) if rows[i][1:4]==[side,k,t])
                    row=rows[cursor]
                    assert row[1:4]==[side,k,t] and row[5:]==triples
                    assert side or row[4]==d
                    evidence.append('    · exact fun _ _ => '+claims[cursor])
                    unused.remove(cursor)
            checks.append("  · intro i; fin_cases i\n"+'\n'.join(evidence))
        assert not unused
        return ('pure_node verifiedM404 '+nums(self.options[c-10])+' '+raw+' (by\n'+
          '  refine ⟨'+claims[0]+',by decide +kernel,'+claims[1]+','+claims[2]+',?_,?_⟩\n'+
          '\n'.join(checks)+') (by decide +kernel)')

    def paired(self,payload,rows,claims):
        terms=['none']*4
        marks=[pack([0]*5)]*4
        facts=['⟨by rfl,le_rfl⟩']*4
        index=0
        for slot,e,t,x,*v in payload:
            extra='le_rfl'
            w=0
            if t<0:
                w=rows[index][1]
                extra='extraScore '+claims[index]
                index+=1
            op,y,p,z,u=rows[index]
            assert op=='lower'
            marks[slot]=pack([y,p,z,u,w])
            facts[slot]=pack([claims[index],extra])
            index+=1
            speed=('.fast '+nums([e,x,t]) if t>0 else
                   '.diag '+nums([e,x,-t]) if t<0 else '.freeze')
            assert t or e==1
            terms[slot]='some '+pack([speed,*[pack(v[j:j+3]) for j in range(0,18,3)],*v[18:]])
        assert index==len(rows)
        return 'reuseNode verifiedM404 '+pack(terms)+' '+pack(marks)+' '+pack(facts)+' (by decide +kernel)'

    def emit(self,b,g):
        n,bs,c,*rest=g
        name='n715_'+str(n)
        if c=='import':
            self.imports.add('Tree715_'+str(n))
            return name
        if c=='split':
            i,m,u,d=rest
            proof=f'joinNode {i} ({m}) '+self.emit(b,u)+' '+self.emit(b,d)+' (by decide +kernel)'
        else:
            tag,ref,body=rest
            if tag=='old':
                self.imports.add(f'Geometry.M715Leaf{body}')
                l,h=zip(*bs)
                proof=f'oldNode {vec(l)} {vec(h)} (@geo{b}_{n}) (by decide +kernel)'
            elif tag in ('paired','ordinary'):
                i,start,count=ref
                rows=[]
                claims=[]
                for j in range(start,start+count):
                    node,t,op,*a=self.ledger_for(i)[j].split()
                    assert (int(node),int(t))==(n,c)
                    rows.append([op.decode(),*map(int,a)])
                    claims.append(self.fact(i,j))
                proof=self.paired(body,rows,claims) if tag=='paired' else self.ordinary(c,rows,claims)
            else:
                assert tag in {'basic','empty','radius','edge','extra','angle'}
                proof=f'tagNode verifiedM404 .{tag} (by decide +kernel)'
        self.body.append(f'theorem {name} : NodeOK {boolean(b)} {box(bs)} := {proof}')
        return name


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--map',type=Path,required=True)
    p.add_argument('--inputs',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--parts',type=int,default=PARTS)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--part',type=int)
    mode.add_argument('--join',action='store_true')
    a=p.parse_args()
    meta=json.loads((a.inputs/'plan.json').read_text())
    assert meta['sha256']==digest(a.map) and a.parts==PARTS
    a.out.mkdir(exist_ok=True,parents=True)
    pf=Proof(a.out)
    if a.join:
        assert not meta['sample'] and len(meta['roots'])==2
        names=[pf.emit(b,g) for b,g in enumerate(meta['roots'])]
        pf.body.append('theorem finished715 : Sphere.Tasks.M715 := root_complete '+' '.join(names))
        pf.flush('Final715',final=True)
        title='join'
    else:
        assert 0<=a.part<a.parts
        with zstandard.open(a.inputs/f'part{a.part}.zst','rt',encoding='utf8') as f:
            for line in f:
                b,g=json.loads(line)
                pf.emit(b,g)
                pf.flush('Tree715_'+str(g[0]))
        title=str(a.part)
    (a.out/f'plan715-{title}.json').write_text(json.dumps(pf.plan),encoding='utf8')
    print('M715',title,'modules',len(pf.plan))


if __name__=='__main__':
    main()
