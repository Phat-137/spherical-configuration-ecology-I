"""Generate M412 fixed Bernstein certificates from the original integer coefficients."""
import ast, math, re
from pathlib import Path
from functools import lru_cache
root=Path(__file__).resolve().parents[1]/'formal/SphereWork/M412'

def bern(a):
    n=len(a)-1
    L=math.lcm(*(math.comb(n,j) for j in range(n+1)))
    return tuple(sum(a[j]*math.comb(i,j)*(L//math.comb(n,j)) for j in range(i+1)) for i in range(n+1))

def tr(m):
    return tuple(zip(*m))

def left(a):
    out=[]
    while a:
        out.append(a[0] << (len(a)-1))
        a=tuple(x+y for x,y in zip(a,a[1:]))
    return tuple(out)

def right(a):
    return left(a[::-1])[::-1]

def children(m):
    if isinstance(m[0],int):
        return left(m),right(m)
    return tuple(tr(tuple(map(f,m))) for f in (left,right))

def positive(m):
    return min(m)>=0 if isinstance(m[0],int) else all(min(r)>=0 for r in m)

def old(m):
    if positive(m):return 0,0
    a,b=map(old,children(m))
    return 1+a[0]+b[0],1+max(a[1],b[1])


def plan(m,dim):
    # Both bisection orders give identical scaled coefficients on each rectangle.
    # Keep |depth_x-depth_y| <= 5. Within that class, minimise forks, then swaps.
    @lru_cache(None)
    def solve(m,balance):
        if positive(m):
            return 0,0,'.leaf'
        choices=[]
        for flip in range(dim):
            d=-balance if flip else balance
            if d>=5 and dim==2:continue
            l,r=children(tr(m) if flip else m)
            a,b=(solve(z,-d-1 if dim==2 else 0) for z in (l,r))
            proof=f'(.fork {a[2]} {b[2]})'
            if flip:proof=f'(.swap {proof})'
            choices.append((1+a[0]+b[0],flip+a[1]+b[1],proof))
        return min(choices)
    result=solve(m,0)
    solve.cache_clear()
    return result

original=final=swaps=count=0
for p in sorted(root.glob('Cert*.lean')):
    s=p.read_text(encoding='utf8')
    trees={}
    for name,data in re.findall(r'^def (\w+c) : List .*? :=\s*(.*)$',s,re.M):
        a=ast.literal_eval(data)
        dim=1 if isinstance(a[0],int) else 2
        m=bern(a) if dim==1 else tr(tuple(map(bern,tr(tuple(map(bern,a))))))
        n,_=old(m)
        k,w,t=plan(m,dim)
        original+=n
        final+=k
        swaps+=w
        count+=1
        trees[name]=t
    assert trees
    s=re.sub(r'^private def plan_\w+ : Plan[12] := .*\n','',s,flags=re.M)
    def update(match):
        op,arg=match.groups()
        key='V15c' if arg=='V15b' else arg.split()[-1][:-1]
        return op+' plan_'+key+' '+arg
    s,num=re.subn(r'(check[12]Z(?:_sound)?) (?:23|43|plan_\w+|[.()a-z ]+) (V15b|\(bern[12]Z \d+ \w+\))',update,s)
    assert num==2*len(trees)+int('V15c' in trees),p
    plans=''.join(f'private def plan_{key} : Plan{dim} := {tree}\n' for key,tree in trees.items())
    s=s.replace('open Sphere.Work.M412\n','open Sphere.Work.M412\n'+plans)
    p.write_bytes(s.encode())
assert count==130
print(count,'certificates, splits:',original,'->',final,'axis swaps:',swaps)
