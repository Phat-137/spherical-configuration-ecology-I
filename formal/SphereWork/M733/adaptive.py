"""Emit adaptive M733 leaves and forest. Use --leaf I for one leaf, --forest for assembly."""
import argparse, io, json, math, struct, subprocess, tempfile
from pathlib import Path
import zstandard
import forest733 as forest
import params733
from archive_routes import Leaf, dirs, key, mid, S, canon
from generate733 import render

def records():
    data=[]
    for i in range(4):
        path=Path(__file__).resolve().parents[2]/f'witnesses/adaptive733/Adaptive{i}.jsonl.zst'
        with zstandard.open(path,'rt') as f:
            data.extend(map(json.loads,f))
    data.sort(key=lambda r:r[0][0])
    start=1
    for job,*_ in data:
        assert job[0]==start and job[1]>=start
        start=job[1]+1
    assert start==forest.LAST+1 and len(data)==1322
    return data

def row(i,item):
    job,raw,_,_=item
    t=raw.split()
    assert int(t[0])==job[2]
    return [None]*4+[job[2],'V',i,*[[float(x).hex() for x in t[j:j+7]] for j in [1,8]],list(map(int,t[15:]))]

def unpack(i,item,exe):
    job,raw,record,p=item
    _,_,num,n,pairs,tris,count,w=job
    r=row(i,item)
    data=str(n)+' '+' '.join(raw.split()[1:15])+'\n'
    hdr,*matrix=subprocess.check_output([str(exe)],input=data,text=True).splitlines()
    assert list(map(float,hdr.split()))==p and len(matrix)==9*w
    tokens=record.split()
    assert list(map(int,tokens[:5]))==[num,pairs,tris,count,w]
    j=tokens.index('-1',5)
    ops=iter(map(int,tokens[5:j]))
    tab={}
    alpha={}
    for pos in range(j+1,len(tokens),10):
        t=list(map(float,tokens[pos:pos+10]))
        assert all((x*S).is_integer() for x in t[:6])
        a,b=[tuple(int(S*x) for x in t[k:k+3]) for k in (0,3)]
        assert (a,b)==key(a,b)
        tab[a,b]=t[6:9]
        if a==b:alpha[a]=t[9]
    assert len(tab)==pairs
    Q=1<<32
    bl,bh,ml,mh=p[65:]
    low=[]
    for sign in (1,-1):
        for k in [4,5,None,6]:
            v=sign*float.fromhex(r[7][k])-float.fromhex(r[8][k]) if k else -.03
            m=math.floor(v*Q)-1
            low.append(max(0,m) if k and r[9][k]==sign else m)
    cuts=[]
    buf=bytearray([1])
    def drop(a,b,c,sign):
        code=next(ops)
        buf.append(code)
        m,k=divmod(code,9)
        line=[low[m],0 if k==8 else low[k]]
        for point in [a,b,c]:
            h,y,z=[sign*x for x in point]
            def up(l,u,x):return (math.ceil(u*Q)+1 if x>=0 else math.floor(l*Q)-1)*x
            v=[Q*h,Q*y,Q*z,up(bl,bh,z)+up(ml,mh,y),-Q*h,-Q*y,-Q*z,up(bl,bh,-z)+up(ml,mh,-y),0]
            line.extend([v[m],v[k]])
        cuts.append(' '.join(map(str,line)))
    log=[f'Q {w}',*matrix]
    def walk(a,b,c):
        op=next(ops)
        buf.append(op)
        if op==4:
            drop(a,b,c,1)
            drop(a,b,c,-1)
        elif op:
            for _ in range(op-1):a,b,c=b,c,a
            d=mid(a,b)
            walk(d,a,c)
            walk(d,b,c)
        else:
            for x,y in [(a,a),(b,b),(c,c),(a,b),(b,c),(c,a)]:
                x,y=key(x,y)
                if (x,y) not in tab:continue
                v=tab.pop((x,y))
                if x==y:buf.append(([0]+[2**-k for k in range(1,9)]).index(alpha[x]))
                buf.extend(struct.pack('<B3d',8,*v))
                L=alpha[canon(x)]*alpha[canon(y)]*(1 if x==y else -.5)
                log.append(' '.join(map(str,[*[z/S for z in x+y],*v,L])))
    for tri in dirs():walk(*tri)
    assert not tab and next(ops,None) is None
    log='\n'.join(log)+'\n'
    leaf=Leaf(io.BytesIO(buf),log,'\n'.join(cuts))
    assert len(leaf.cells)==tris and len(leaf.codes)==count
    return render(i,leaf,r,p,log,0,1,standalone=True)

def prune(items):
    roots,leaves=forest.forest()
    rows={t[0][2]:row(i,t) for i,t in enumerate(items,1)}
    seen=[]
    def walk(n):
        if n.index in rows:
            seen.append(n.index)
            return forest.Node(n.index,n.region,leaf=len(seen))
        if n.leaf is not None:
            b,j,l,path,kind,_,center,rad,sig=leaves[n.index]
            assert kind=='G'
            rows[n.index]=[b,j,l,path,n.index,kind,None,list(map(float.hex,center)),list(map(float.hex,rad)),sig]
            return forest.Node(n.index,n.region,leaf=max(1,len(seen)))
        return forest.Node(n.index,n.region,n.axis,n.cut,walk(n.l) if n.l else None,walk(n.r))
    roots=list(map(walk,roots))
    assert seen==[t[0][2] for t in items] and len(rows)==len(items)+72
    return roots,rows

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--zig',type=Path)
    cli.add_argument('--leaf',type=int,nargs='+')
    cli.add_argument('--forest',action='store_true')
    a=cli.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    items=records()
    if a.leaf:
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'extract.cpp'
            exe=Path(d)/'extract'
            f.write_text(program(),encoding='utf8')
            cmd=[str(a.zig.resolve()),'c++'] if a.zig else ['clang++']
            subprocess.run(cmd+['-std=c++20','-ffp-contract=off','-UNDEBUG','-O2',str(f),'-o',str(exe)],check=True)
            for i in a.leaf:
                assert 1<=i<=len(items)
                (a.out/f'Archive733Leaf{i}.lean').write_text(unpack(i,items[i-1],exe),encoding='utf8')
    if a.forest:
        roots,rows=prune(items)
        params=forest.parameters([r for r in rows.values() if r[5]=='G'],a.zig.resolve() if a.zig else None)
        groups={i:min(i+15,len(items)) for i in range(1,len(items)+1,16)}
        for lo,hi in groups.items():forest.group(a.out,roots,rows,params,lo,hi)
        forest.join(a.out,roots,groups,len(items))

def program():
    return params733.program().replace('static_assert(ntest==23||ntest==28);','').replace('  for(int i=1;i<7;i++)cin>>b.t[i];','  assert(ntest==9||ntest==13||ntest==17||ntest==20||ntest==22||ntest==23); for(int i=1;i<7;i++)cin>>b.t[i];').replace('constexpr int ntest=23;', 'int ntest=23;').replace('while(cin>>b.t[0])','while(cin>>ntest>>b.t[0])')
if __name__=='__main__':main()
