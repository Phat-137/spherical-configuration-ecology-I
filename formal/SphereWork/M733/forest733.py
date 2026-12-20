"""M733 forest, with exactly the original dyadic boxes, cuts and sign folds.

For --first A --last B, generate only groups meeting this inclusive V interval.
G leaves belong to the preceding V number (or 1 before the first V). After
building the groups, --join --cached DIR uses their .oleans in any order.
"""
import argparse
import bisect
from fractions import Fraction as Q
from pathlib import Path
import json
import math
import subprocess
import tempfile
import zstandard
import params733

ROOT = params733.src.parents[1]/'regions'/'force.tree'
WEIGHTS = [1.2,.9,1.,1.6,.24,.2,.65]
ROOTS = [(506,538,22,25,5,10,17,4),(500,564,80,16,10,20,30,8)]
LAST = 37418
NS = 'Sphere.M733Proof.Mid'


def program():
    # Extract the same five root witnesses without calling good().
    return params733.program().split('int main(){')[0] + """
int main(){
  cout.precision(17);
  Box b;
  while(cin>>b.t[0]){
    for(int i=1;i<7;i++)cin>>b.t[i];
    for(auto &x:b.r)cin>>x;
    // Same short-circuit order as force.cpp::run, with .feasible expanded.
    F x=b.get(1),y=b.get(2);
    int code=0;
    if((y+x).lo()>.08)code=1;
    else if((y+x).hi()<-.08)code=2;
    else if((y-x).lo()>.08)code=3;
    else if((y-x).hi()<-.08)code=4;
    Geo o(b);
    const double T=.37000000001;
    for(int i=0; !code && i<5; ++i){
      if(o.t[i].lo()>T)code=10+3*i;
      else if((o.t[i]+o.w[i]).lo()>T)code=11+3*i;
      else if((o.t[i]-o.w[i]).lo()>T)code=12+3*i;
      o.wa[i]=min(o.wa[i],1+T-o.low[i]+eps);
    }
    if(!code && o.d.lo()>.03)code=25;
    if(!code && o.d.hi()<-.03)code=26;
    if(!code){
      double hi=-1;
      for(int i=0;i<10;i++)hi=max(hi,o.high[i]+o.wa[i]-1);
      if(hi<.27999999)code=27;
    }
    assert(code);
    cout<<code;
    cout<<"\\n";
  }
}
"""


def parameters(rows,zig):
    if not rows:return {}
    with tempfile.TemporaryDirectory() as work:
        f=Path(work)
        (f/'g.cpp').write_text(program(),encoding='utf8')
        cmd=[str(zig),'c++'] if zig else ['clang++']
        subprocess.run(cmd+['-std=c++20','-ffp-contract=off','-UNDEBUG','-O1','g.cpp','-o','g'],cwd=f,check=True)
        data=''.join(' '.join(str(float.fromhex(x)) for x in r[7]+r[8])+'\n' for r in rows)
        result=subprocess.check_output([str(f/'g')],input=data,text=True).splitlines()
        assert len(rows)==len(result)
        params={}
        for r,line in zip(rows,result):
            p=list(map(float,line.split()))
            assert len(p)==11
            code=int(p[10])
            if code not in (1,2,3,4,21):
                raise ValueError(f'unsupported G reason {code} at node {r[4]}')
            params[r[4]]=p[:10],code
        return params


def q(v):
    value=Q(v)
    return str(value.numerator) if value.denominator==1 else f'({value.numerator}/{value.denominator})'


def vec(xs):
    return '!['+','.join(q(x) for x in xs)+']'


def pairs(xs):
    return '!['+','.join('('+q(x)+','+q(y)+')' for x,y in xs)+']'


def inp(r,p):
    return '⟨⟨'+vec(map(float.fromhex,r[7]))+','+vec(map(float.fromhex,r[8]))+'⟩,'+pairs(zip(p[::2],p[1::2]))+'⟩'


class Node:
    def __init__(self,index,region,axis=None,cut=None,left=None,right=None,leaf=None):
        self.index,self.region,self.axis,self.cut=index,region,axis,cut
        self.l,self.r,self.leaf=left,right,leaf
        if leaf is not None:
            self.first=self.last=leaf
        else:
            self.first=(left or right).first
            self.last=right.last


def forest():
    routes=iter(ROOT.read_text().splitlines())
    counter=v=parent=0
    allroots=[]
    leaves={}
    def walk(region,center,radius,sig,path):
        nonlocal counter,v
        counter+=1
        here=counter
        code=next(route)
        if code!='S':
            assert code in ('G','V')
            if code=='V':v+=1
            leaves[here]=(branch,j,l,path,code,v if code=='V' else None,center,radius,sig)
            return Node(here,region,leaf=max(1,v))
        i=max(range(7),key=lambda i:radius[i]*WEIGHTS[i])
        half=radius[i]*.5
        rad=radius.copy()
        rad[i]=half+2.**-41
        t=Q(center[i])
        u,w=region[i]
        assert u < t < w
        c=center.copy()
        c[i]-=half
        a=None
        if i<4 or any(center[4:]):
            sign=sig.copy()
            if not t:sign[i]=-1
            a=walk(region[:i]+[(u,t)]+region[i+1:],c.copy(),rad,sign,path+'-')
            c[i]+=2*half
        else:
            assert not t and all(x==-y for x,y in region[4:])
            c[i]=half
        sign=sig.copy()
        if not t:sign[i]=1
        b=walk(region[:i]+[(t,w)]+region[i+1:],c,rad,sign,path+'+')
        return Node(here,region,i,t,a,b)

    def stitch(nodes,i):
        nonlocal parent
        if len(nodes)==1:return nodes[0]
        m=len(nodes)//2
        a=stitch(nodes[:m],i)
        b=stitch(nodes[m:],i)
        reg=a.region.copy()
        assert reg[i][1]==b.region[i][0]
        reg[i]=reg[i][0],b.region[i][1]
        parent+=1
        return Node('B'+str(parent),reg,i,b.region[i][0],a,b)

    for branch,root in enumerate(ROOTS):
        b0,b1,x,y,z,h,k,d=[a/1000 for a in root]
        n=math.ceil((b1-b0)/.007)
        m=math.ceil(x/.006)
        a=(b1-b0)/n
        b=2*x/m
        l0,l1,x0,*rest=[Q(a,1000) for a in root]
        A=(l1-l0)/n
        B=2*x0/m
        forest=[]
        for j in range(n):
            row=[]
            for l in range(m):
                route=iter(next(routes))
                region=[(l0+j*A,l0+(j+1)*A),(-x0+l*B,-x0+(l+1)*B)]+[(-u,u) for u in rest]
                row.append(walk(region,[b0+(j+.5)*a,-x+(l+.5)*b]+[0.]*5,
                    [u+1e-10 for u in [.5*a,.5*b,y,z,h,k,d]],[0]*7,''))
                assert next(route,None) is None
            forest.append(stitch(row,1))
        allroots.append(stitch(forest,0))
    assert next(routes,None) is None and v==LAST and counter==78382
    return allroots,leaves


def records(path,leaves,first,last):
    out={}
    with zstandard.open(path,'rt',encoding='utf8') as src:
        v=0
        for line in src:
            row=json.loads(line)
            if row[5]=='V':v+=1
            if v>last:break
            if max(v,1)<first:continue
            b,j,l,s,n,c,i,t,r,d=row
            assert leaves[n]==(b,j,l,s,c,i,list(map(float.fromhex,t)),list(map(float.fromhex,r)),d)
            assert c=='G' or v==i
            out[n]=row
    return out


def header(modules):
    return ''.join('import '+m+'\n' for m in sorted(modules|{'SphereWork.M733.Forest'}))+f"""
namespace {NS}
open Forest
set_option maxHeartbeats 0
set_option maxRecDepth 16384
"""


def name(lo,hi):
    return f'Forest733x{lo}to{hi}'


def subtrees(node,l,h):
    if node.first>h or node.last<l:return
    if l<=node.first and node.last<=h:
        yield node
    else:
        if node.l:yield from subtrees(node.l,l,h)
        yield from subtrees(node.r,l,h)


def branch(n,f):
    if n.l:
        return f'(Forest.split {n.axis} {q(n.cut)}\n{f(n.l)}\n{f(n.r)})'
    return f'(Forest.reflect {n.axis}\n{f(n.r)} (by decide +kernel))'


def group(folder,roots,rows,params,lo,hi):
    imports=set()
    def render(n):
        if n.leaf is None:return branch(n,render)
        r=rows[n.index]
        if r[5]=='G':
            roots,code=params[n.index]
            return f'(Forest.useG {inp(r,roots)} {code} (by decide +kernel))'
        i=r[6]
        imports.add(f'Archive733Leaf{i}')
        return f'(Forest.useV Leaf{i}.cert (by decide +kernel))'
    lines=[]
    for root in roots:
        for n in subtrees(root,lo,hi):
            lines.append(f'theorem tree{n.index} : Valid {pairs(n.region)} :=\n{render(n)}')
    mod=name(lo,hi)
    (folder/(mod+'.lean')).write_text(header(imports)+'\n'.join(lines)+'\nend '+NS+'\n',encoding='utf8')
    return mod


def join(folder,roots,groups,last=LAST):
    starts=sorted(groups)
    assert starts[0]==1 and all(groups[l]+1==h for l,h in zip(starts,starts[1:]+[last+1]))
    imports=set()
    chunks=[]
    def render(n,depth=0):
        start=starts[bisect.bisect_right(starts,n.first)-1]
        if n.last<=groups[start]:
            imports.add(name(start,groups[start]))
            return f'(Forest.align tree{n.index} (by decide +kernel))'
        term=branch(n,lambda child:render(child,depth+1))
        if depth and depth%7==0:
            chunks.append(f'theorem stitch{n.index} : Valid {pairs(n.region)} :=\n{term}')
            return f'(Forest.align stitch{n.index} (by decide +kernel))'
        return term
    body='\n'.join(f'theorem root733x{i} : Valid r{i} :=\n'+render(n) for i,n in enumerate(roots))
    body+="""
theorem finished733 : Sphere.Tasks.M202 → Sphere.Tasks.M401 → Sphere.Tasks.M201 → Sphere.Tasks.M733 :=
  Forest.complete root733x0 root733x1
end Sphere.M733Proof.Mid
#print axioms Sphere.M733Proof.Mid.finished733
"""
    (folder/'Final733.lean').write_text(header(imports)+'\n'.join(chunks)+'\n'+body,encoding='utf8')


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--first',type=int)
    cli.add_argument('--last',type=int)
    cli.add_argument('--map',type=Path,default=Path('M733.jsonl.zst'))
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--join',action='store_true')
    cli.add_argument('--cached',type=Path)
    cli.add_argument('--zig',type=Path)
    a=cli.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    roots,leaves=forest()
    if a.join:
        groups={}
        for path in a.cached.rglob('Forest733x*to*.olean'):
            lo,hi=map(int,path.stem.split('x')[-1].split('to'))
            assert lo not in groups or groups[lo]==hi
            groups[lo]=hi
        join(a.out,roots,groups)
        label='join'
        mods=['Final733']
    else:
        assert 1<=a.first<=a.last<=LAST
        rows=records(a.map,leaves,a.first,a.last)
        params=parameters([r for r in rows.values() if r[5]=='G'],a.zig)
        mods=[group(a.out,roots,rows,params,i,min(i+63,a.last)) for i in range(a.first,a.last+1,64)]
        label=f'{a.first}-{a.last}'
    (a.out/('forest733-'+label+'.json')).write_text(json.dumps(mods))
    print('forest',label,len(mods),'modules')


if __name__=='__main__':
    main()
