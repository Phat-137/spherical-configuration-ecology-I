"""M715 supplemental data. Input is recover.py's original map, not a search.
All split coordinates, signed slots and variation bytes are read verbatim.
"""
from pathlib import Path
from itertools import islice
import argparse, collections, hashlib, json, lzma, subprocess, tempfile
import packet_sample
from basic_bool import check
import zstandard

ROOT = Path(__file__).resolve().parents[2]
SEVEN = ROOT / "witnesses/seven"
S = 1 << 36
PARTS = 54


def source():
    s = packet_sample.source()
    a, b = s.index('bool check(Box'), s.index('    // e=d')
    body = s[a:b].replace('y.h=min(y.h,hi);return true;', 'y.h=min(y.h,hi);return bool(1);')
    body = body.replace('x=I(lo,hi);return true;', 'x=I(lo,hi);return bool(1);')
    tags = iter(['empty']*5 + ['basic','radius','edge','extra','angle'])
    import re
    body = re.sub('return true;',lambda _: 'return emitTag("'+next(tags)+'");',body)
    assert next(tags,None) is None
    s=s[:a]+'''bool emitTag(const char *t){
      assert(!mask);cout<<branch<<" "<<indexNode<<" "<<t<<"\\n";return true;
    }
''' + body + s[b:]
    a,b=s.index('        auto outI='),s.index('        auto record=')
    s=s[:a]+'''        cout<<" "<<e<<" "<<t;
        // The code used x=0 as a placeholder only when t=0.
        if(t!=0){assert(x.l==x.h&&x.l%S==0);cout<<" "<<x.l/S;}
        else cout<<" 0";
        // Check OrderI.test for the exact speed byte before distributing work.
        // For diagonal variations Fxy is positive on viable points, although
        // xy.pos() can have lower endpoint zero on the enclosing box.
        assert(B.l>=0 && e>=0 && B0.l>=0 && D1.l>=0);
        assert(yb.h<=0 && pb.h<=0 && nb.h<=0);
        if(t<0){
          assert((a+b).l>0 && W1.l>=0 && D.h<=0);
          assert((4*(e*m-b*x-d*M*H/m+B*H*(h+k))-2*a*z).l>0);
          assert(B1.l>=0 && a.l>=0 && D.h<=-a.h);
          assert(-a.l<=min({Np.l,Nm.l,Y.l,Yl.l,Pm.l}));
          assert(w0.l>=max(Np.h,Nm.h) && at(w0)>=0);
        }else{
          assert(B.l==0 && B.h==0 && W1.l==0 && W1.h==0);
          assert((B1-D*B0).l>0);
        }
        assert(at(Yh,3)>=0 && at(Pp,2)>=0 && at(Z)>=0 && at(X,1)>=0);
''' + s[b:]
    # The old lower rows were already proved, the only new outputs
    # are the interval inputs to the component-wise lower bound.
    return s


def rootbox(big):
    v=([(700,870),(70,300),(620,800),(0,240)] if big else
       [(620,807),(0,300),(550,807),(0,400)])
    return tuple((a*S//1000,(b*S+999)//1000) for a,b in v+[(0,1000),(0,1000)])


def readmap(path):
    with zstandard.open(path,'rt',encoding='utf8') as src:
        yield from map(json.loads,src)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--map',type=Path,default=Path('M715.jsonl.zst'))
    p.add_argument('--zig',type=Path)
    p.add_argument('--sample',type=int,help='Only generate a local smoke-test prefix. No final theorem.')
    a=p.parse_args()
    out=a.out
    out.mkdir(parents=True,exist_ok=True)
    assert a.sample is None or a.sample>0
    raw=lzma.decompress((SEVEN/'M715.tree.xz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==(SEVEN/'M715.txt').read_text().split()[2]
    with tempfile.TemporaryDirectory() as folder:
        dest=Path(folder)
        (dest/'plan.cpp').write_text(source(),encoding='utf8')
        cmd=[str(a.zig),'c++'] if a.zig else ['clang++']
        subprocess.run(cmd+['-O0' if a.sample else '-O2','-std=c++20','-UNDEBUG','-ffp-contract=off','plan.cpp','-o','plan'],cwd=dest,check=True)
        with (dest/'data').open('w') as f:
            for row in islice(readmap(a.map), a.sample):
                b,n,c,box,vel,mask,ref=row
                if c==2: print(packet_sample.encode(row),file=f)
                elif c==1 and not check(*zip(*box),c,b):
                    print(b,n,0,0,*[z for pair in box for z in pair],file=f)
        with (dest/'data').open() as f,(dest/'output').open('w') as o:
            subprocess.run([str(dest/'plan')],stdin=f,stdout=o,check=True)
        with (dest/'output').open() as data:
            partition(a,raw,data)


def partition(a,raw,data):
    out=a.out
    rows=iter(islice(readmap(a.map),a.sample))
    pos=node=old=leaves=0
    size=[0]*PARTS
    groups=[[] for _ in size]
    counts=collections.Counter()

    def leaf(branch,n,c,box):
        nonlocal old,leaves,pos
        b,i,t,coords,vel,mask,ref=next(rows)
        assert (branch,n,c,box)==(b,i,t,tuple(map(tuple,coords)))
        assert vel==list(raw[pos:pos+len(vel)])
        pos+=len(vel)
        leaves+=1
        if c==1 and check(*zip(*box),c,b):
            tag='old'
            payload=old//256
            old+=1
            cost=1
        elif c==1:
            j,k,tag=next(data).split()
            assert (b,n)==(int(j),int(k))
            payload=None
            cost=3
        elif c==2:
            tag='paired'
            payload=[]
            offset=ref[1]
            for slot in range(4):
                if mask>>slot&1:
                    j,k,o,s,byte,e,t,x,*ys=map(int,next(data).split())
                    assert (b,n,offset,slot,vel[len(payload)])==(j,k,o,s,byte)
                    assert len(ys)==22
                    payload.append([slot,e,t,x,*ys])
                    offset+=1+(t<0)
            assert offset==ref[1]+ref[2]
            cost=16*len(payload)
        else:
            assert 10<=c<=47
            tag='ordinary'
            payload=None
            cost=20
        counts[tag]+=1
        return [n,box,c,tag,ref,payload],cost

    def save(b,g,w):
        j=min(range(PARTS),key=size.__getitem__)
        size[j]+=w
        groups[j].append([b,g])
        return [g[0],g[1],'import',j]

    def walk(b,box):
        nonlocal pos,node
        node+=1
        here=node
        t=raw[pos]
        pos+=1
        if t<100: return leaf(b,here,t,box)
        i=t-100
        l,h=box[i]
        m=(l+h)//2
        assert l<m<h
        u,s=walk(b,box[:i]+((m,h),)+box[i+1:])
        d,r=walk(b,box[:i]+((l,m),)+box[i+1:])
        if s<0 or r<0 or s+r>3400:
            if s>=0: u=save(b,u,s)
            if r>=0: d=save(b,d,r)
            return [here,box,'split',i,m,u,d],-1
        return [here,box,'split',i,m,u,d],s+r

    if a.sample:
        for row in islice(readmap(a.map),a.sample):
            b,n,c,box,vel,mask,ref=row
            pos=n-1+pos-(0 if leaves==0 else last)
            last=n
            assert raw[pos]==c
            pos+=1
            g,w=leaf(b,n,c,tuple(map(tuple,box)))
            groups[0].append([b,g])
        roots=[]
    else:
        roots=[]
        for b in range(2):
            g,w=walk(b,rootbox(b))
            roots.append(save(b,g,w) if w>=0 else g)
        assert node==419564 and pos==len(raw) and leaves==209783
    assert next(rows,None) is None and not data.readline()
    for j,chunk in enumerate(groups):
        with zstandard.open(out/f'part{j}.zst','wt',encoding='utf8') as f:
            for g in chunk: print(json.dumps(g,separators=(',',':')),file=f)
    meta=dict(sample=a.sample,sha256=digest(a.map),roots=roots,counts=dict(counts),load=size)
    (out/'plan.json').write_text(json.dumps(meta,separators=(',',':')),encoding='utf8')
    print('M715',counts, 'parts',len(groups),'load',min(size),max(size))


if __name__=='__main__':
    main()
