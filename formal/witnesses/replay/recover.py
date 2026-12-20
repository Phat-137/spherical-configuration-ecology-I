"""Recover exact tree addresses and point each leaf at existing comparison rows.
The old endpoint, hinge, affine and cone tests are never evaluated here.
"""
from pathlib import Path
from collections import Counter
from itertools import groupby
import hashlib, json, lzma, math, sys, tarfile, subprocess as sp
from prepare import here, root, seven, sizes

def inventory(task):
    nodes={}
    for i in range(sizes[task]):
        row=0
        with tarfile.open(f'inputs/{i}.tgz','r:gz') as tar, tar.extractfile('./rows') as f:
            for key,group in groupby(f,lambda l:int(l.split(None,1)[0])):
                assert key not in nodes
                ops=[]
                for line in group:
                    _,tag,op,_=line.split(None,3)
                    ops.append(op)
                nodes[key]=(int(tag),i,row,len(ops),ops.count(b'chord'))
                row+=len(ops)
        assert row>0
    return nodes

def lengths715(data):
    # A type-2 payload has no length byte. Recover its length from the
    # signs of pc and C only. Drop the derivative tests entirely.
    s=(seven/'M715.cpp').read_text()
    pre=s[:s.index('    I yp=1-u.sq()')]
    post=s[s.index('L nodes=0;'):]
    post=post[:post.index('int check1(')]+post[post.index('ifstream stream4;'):]
    post=post[:post.index('void solve(')]+'void solve(Box b){verify(b);}\n'+post[post.index('int original()'):]
    post=post[:post.index(' assert(c>0);kind[c]')]+r'''
 if(c==2){int n=0;mask=0;check(b);
   for(int j=0;j<4;++j)if(mask&(1<<j)){recv();++n;}
   assert(n>0);lengths<<nn<<" "<<mask<<"\n";}
}
'''+post[post.index('void solve('):]
    pre=pre.replace('int tag;bool check','ofstream lengths("masks");int mask;int tag;bool check')
    s=pre+r'''
 int j=0;
 for(int sp:{-1,1})for(int sy:{-1,1}){
   if((sp*pc).h>=0&&(sy*C).h>=0)mask|=1<<j;
   ++j;
 }
 return true;
}
'''+post
    Path('length.cpp').write_text(s)
    Path('shape.bin').write_bytes(data)
    sp.run(['clang++','-std=c++20','-O2','-ffp-contract=off','length.cpp','-o','length'],check=True)
    sp.run(['./length','read','shape.bin'],check=True)
    return dict(tuple(map(int,l.split())) for l in Path('masks').open())

def roots(task):
    if task=='M712':
        return [[(0,2**39)]*3+[(0,2**40)]*3]
    s=2**(25 if task=='M714' else 36)
    arr=[]
    for big in [False,True]:
        spans=[(700,870),(70,280 if task=='M714' else 300),(620,800)] if big else [(620,807),(0,300),(550,807)]
        if task=='M714':
            spans+=[(0,280 if big else 460),(0,620 if big else 680)]
            last=[(0,(2*s+2)//3),(2*s//3,s)]
        else:
            spans+=[(0,240 if big else 400),(0,1000)]
            last=[(0,s)]
        arr.extend([[(a*s//1000,(b*s+999)//1000) for a,b in spans]+[pair] for pair in last])
    return arr

def recover7(task,out):
    raw=lzma.decompress((seven/(task+'.tree.xz')).read_bytes())
    assert hashlib.sha256(raw).hexdigest()==(seven/(task+'.txt')).read_text().split()[2]
    masks=lengths715(raw) if task=='M715' else {}
    pointers=inventory(task)
    node=pos=0
    tags=Counter()
    def walk(box):
        nonlocal node,pos
        node+=1
        here=node
        code=raw[pos]
        pos+=1
        if code>=100:
            i=code-100
            l,u=box[i]
            mid=(l+u)//2
            assert l<mid<u
            for interval in [(mid,u),(l,mid)]:
                child=box.copy()
                child[i]=interval
                walk(child)
            return
        tags[code]+=1
        ref=pointers.pop(here,None)
        need={'M712':code==8,'M714':code>=7,'M715':code!=1}[task]
        assert bool(ref)==need and (not ref or ref[0]==code),(task,here,code,ref)
        mask=masks.pop(here,0)
        n=mask.bit_count() if mask else ref[4] if task=='M712' and ref else 0
        payload=list(raw[pos:pos+n])
        pos+=n
        if task=='M715' and code==2:assert mask and len(payload)==n
        if task=='M712' and code==1:
            assert box[4][0]+box[3][0]>2**40 or box[3][0]>box[5][1]
        out.write(json.dumps([branch,here,code,box,payload,mask,ref and ref[1:4]],separators=(',',':'))+'\n')
    for branch,box in enumerate(roots(task)):walk(box)
    print(task,node,tags)
    assert not pointers and not masks and pos==len(raw)
    assert node=={'M712':529075,'M714':161912,'M715':419564}[task]

def recover8(out):
    raw=(root/'论文全文/cert/mirror/regions/force.tree').read_bytes()
    plan=json.loads((here.parent/'compact733/cone.json').read_text())
    assert hashlib.sha256(raw).hexdigest()==plan['tree']
    routes=iter(raw.decode().splitlines())
    v=node=0
    weights=[1.2,.9,1.,1.6,.24,.2,.65]
    def walk(center,radius,sign,path):
        nonlocal node,v
        node+=1
        code=next(route)
        if code!='S':
            assert code in ('G','V')
            if code=='V':v+=1
            out.write(json.dumps([branch,j,l,path,node,code,v if code=='V' else None,
                [z.hex() for z in center],[z.hex() for z in radius],sign],separators=(',',':'))+'\n')
            return
        i=max(range(7),key=lambda i:radius[i]*weights[i])
        half=radius[i]*.5
        r=radius.copy()
        r[i]=half+2.**-41
        at_zero=center[i]==0.
        both=i<4 or any(center[4:])
        c=center.copy()
        c[i]-=half
        if both:
            s=sign.copy()
            if at_zero:s[i]=-1
            walk(c.copy(),r,s,path+'-')
            c[i]+=2*half
        else:c[i]=center[i]+half
        s=sign.copy()
        if at_zero:s[i]=1
        walk(c,r,s,path+'+')
    for branch,(b0,b1,x,y,z,h,k,d) in enumerate([(.506,.538,.022,.025,.005,.010,.017,.004),(.500,.564,.080,.016,.010,.020,.030,.008)]):
        n=math.ceil((b1-b0)/.007)
        m=math.ceil(x/.006)
        a=(b1-b0)/n
        b=2*x/m
        for j in range(n):
            for l in range(m):
                route=iter(next(routes))
                walk([b0+(j+.5)*a,-x+(l+.5)*b]+[0.]*5,
                     [u+1e-10 for u in [.5*a,.5*b,y,z,h,k,d]],[0]*7,'')
                assert next(route,None) is None
    assert next(routes,None) is None and v==37418
    print('M733',node,v)

if __name__=='__main__':
    task=sys.argv[1]
    with Path(task+'.jsonl').open('w') as out:
        if task=='M733':recover8(out)
        else:recover7(task,out)
