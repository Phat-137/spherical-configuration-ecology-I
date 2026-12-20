"""Reconstruct the degree tangent nodes from the integer angular midpoint.
No witness selection and no interval replay of the tree.
"""
from functools import lru_cache
S=1<<40
STEP=S//65536
def point(t):return t,t
def ratio(a,b):return (a*S//b,-((-a*S)//b))
def mul(a,b):
    p=[x*y for x in a for y in b]
    return min(p)//S,-((-max(p))//S)
def divi(a,n):return a[0]//n,-((-a[1])//n)
def neg(a):return -a[1],-a[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,k):return (a[0]*k,a[1]*k) if k>=0 else neg(times(a,-k))
def mid(a):
    j=sum(a)
    return (abs(j)//2)*(1 if j>=0 else -1)
def atan_inv(n):
    t,v=ratio(1,n),point(0)
    for j in range(32):
        q=divi(t,2*j+1)
        v=add(v,neg(q) if j%2 else q)
        t=mul(t,ratio(1,n*n))
    return add(v,(0,-((-t[1])//65)))
PI=add(times(atan_inv(5),16),times(atan_inv(239),-4))
def square(a):
    lo=max(0,a[0],-a[1])
    hi=max(map(abs,a))
    return lo*lo//S,-((-hi*hi)//S)
@lru_cache(None)
def grid(i):
    y=square(mul(PI,point(i*STEP)))
    t=v=point(S)
    for j in range(1,19):
        t=divi(mul(t,y),(2*j-1)*(2*j))
        v=add(v,neg(t) if j%2 else t)
    return max(-S,v[0]-1),min(S,v[1]+1)
def co(x):
    x=min(abs(x),2*S-abs(x))
    j,u=divmod(x,STEP)
    if not u:return grid(j)
    a,b=grid(j),grid(j+1)
    er=-((-2*STEP*STEP)//S)
    return (max(-S,(a[0]*(STEP-u)+b[0]*u)//STEP-er),
            min(S,-((-(a[1]*(STEP-u)+b[1]*u))//STEP)+er))
def center_z(box):
    a,b,c,h,x,y=map(mid,box)
    C=[co(i) for i in (a,b,c)]
    Z=[co(S//2-i) for i in (a,b,c)]
    vals=[times(mul(C[i],co(j)),1 if i else -1) for i,j in enumerate((h,x,y))]
    vals+=[add(square(p),neg(square(q))) for p,q in zip(C,Z)]
    for sign in (1,-1):
        for i,k,r in [(0,1,h+x),(0,2,y-h),(1,2,x+y-S)]:
            vals.append(add(mul(mul(C[i],C[k]),neg(co(r))),times(mul(Z[i],Z[k]),sign)))
    return [mul(point(max(0,S+mid(v))),ratio(1000000,1270702))[0] for v in vals]
def as_lean(box,rows):
    z=center_z(box)
    rest=''
    for row in reversed(rows):
        op,*args=row
        s,c,n,*uv=map(int,args)
        w='(⟨!'+str([min(x,ratio(104,100)[0]) if n>=12 else x for x in z])+f', ({s}), ({c})⟩ : Witness)'
        if op=='tail':
            assert not rest
            rest=f'(.tail {w} {uv[0]})'
        else:
            assert op=='chord' and rest
            k,u,v=uv
            rest=f'(.chord {w} {k} {u} {v} {rest})'
    return rest

