"""Exact 2^-25 arithmetic for heightFails and fail4."""
from math import isqrt
S = 1 << 25

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def neg(a):
    return -a[1],-a[0]

def sub(a,b):
    return add(a,neg(b))

def mul(a,b):
    t=[x*y for x in a for y in b]
    return min(t)//S,-(-max(t)//S)

def square(a):
    return max(0,a[0],-a[1])**2//S,-(-max(map(abs,a))**2//S)

def root(a):
    return isqrt(S*a[0]),isqrt(max(0,S*a[1]))+1

def project(l,u,large,clip=False):
    a,b,m,H,G,L=zip(l,u)
    one=(S,S)
    h=mul(L,H)
    k=mul(sub(one,L),H)
    d=mul(G,H)
    if clip:
        mh,mk,mm,mq = (5368710,4026532,28286387,14092862) if large else (8724153,6710887,27078427,10066330)
        h=(h[0],min(h[1],mh))
        k=(k[0],min(k[1],mk,mm-l[2]))
        d=(d[0],min(d[1],mk,mq-l[1]))
        rmin,zmin=(8053063,9730785) if large else (11744051,11744051)
        roof=lambda x,floor:isqrt(max(0,(S-floor-square(x)[0])*S))+1
        h=h[0],min(h[1],roof(a,rmin))
        k=k[0],min(k[1],roof(sub(b,d),zmin)-m[0])
    def height(x,y,floor):
        t=sub(sub(one,square(x)),square(y))
        return max(floor,t[0]),t[1]
    r=height(a,h,8053063 if large else 11744051)
    z=9730785 if large else 11744051
    v=height(sub(b,d),add(m,k),z)
    w=height(add(b,d),sub(m,k),z)
    return h,k,d,r,w,v

def check_height(l,u,code,large):
    return any(x>y for x,y in project(l,u,large)[3:])

def check_edge(l,u,code,large,clip=False):
    a,b,m,*_=zip(l,u)
    h,k,d,r2,u2,v2=project(l,u,large,clip)
    r,w,v=map(root,(r2,u2,v2))
    z=add(add(sub(sub(square(b),square(d)),square(m)),square(k)),mul(w,v))
    p=add(add(mul(neg(a),add(b,d)),mul(h,sub(m,k))),mul(r,w))
    n=add(sub(mul(neg(a),sub(b,d)),mul(h,add(m,k))),mul(r,v))
    return max(z[0],p[0],n[0]) > (14092862 if large else 10066330)

def check_turn(l,u,code,large,clip=False):
    a,b,m,H,G,L=zip(l,u)
    h,k,d,r2,u2,v2=project(l,u,large,clip)
    r,w,v=map(root,(r2,u2,v2))
    B=sub((S,S),L)
    t=sub(mul(m,B),mul(b,G))
    z=sub(mul(m,L),mul(a,G))
    turn=sub(mul(L,b),mul(a,B))
    return (turn[0]>=0 and t[0]>=0 and
            mul(mul((2*S,2*S),r),t)[1]<=mul(z,add(w,v))[0])

def check_clip(l,u,code,large):
    return (any(a>b for a,b in project(l,u,large,True)) or
            check_edge(l,u,code,large,True) or check_turn(l,u,code,large,True))

def contract(l,u,large):
    def cap(x,y,z):
        return (x[0],min(x[1],-(-z[1]*S//y[0]))) if y[0]>0 else x
    a,b,m,H,G,L=zip(l,u)
    B=sub((S,S),L)
    h,k,d,*_=project(l,u,large,True)
    H=cap(cap(cap(H,B,k),L,h),G,d)
    G=cap(G,H,d)
    G=cap(G,add(m,add(m,m)),add(a,b))
    G=cap(G,m,mul(add(a,b),B))
    G=cap(G,add(m,m),add(mul(a,L),mul((2*S,2*S),mul(b,B))))
    G=cap(G,add(m,m),add(add(b,b),mul(sub(a,add(b,b)),L)))
    return tuple(zip(a,b,m,H,G,L))

def check_tight(l,u,code,large):
    if min(l[3],l[4])<0:return False
    l,u=contract(l,u,large)
    return u[3]<l[3] or u[4]<l[4] or check_clip(l,u,code,large)

def refine_box(l,u,large):
    l,u=contract(l,u,large)
    h,k,d,*_=project(l,u,large,True)
    u=list(u)
    def roof(t,floor):
        return isqrt(max(0,(S-floor-square(t)[0])*S))+1
    u[0]=min(u[0],roof(h,8053063 if large else 11744051))
    u[2]=min(u[2],roof(sub((l[1],u[1]),d),9730785 if large else 11744051)-k[0])
    return contract(l,u,large)

def check_strong(l,u,code,large):
    if min(l[3],l[4])<0:return False
    l,u=refine_box(l,u,large)
    return any(a>b for a,b in zip(l,u)) or check_clip(l,u,code,large)

def div(a,b):
    if b[0]<=0 or b[1]<=0: return (0,0)
    return mul(a,(S*S//b[1],-(-S*S//b[0])))

def check_six(l,u,code,large):
    if min(l[3],l[4])<0:return False
    l,u=refine_box(l,u,large)
    a,b,m,H,G,L=zip(l,u)
    one,two=(S,S),(2*S,2*S)
    h,k,d,r2,u2,v2=project(l,u,large,True)
    r,w,v=map(root,(r2,u2,v2))
    B=sub(one,L)
    C=mul(two,sub(mul(m,B),mul(b,G)))
    if m[0]>0 and b[0]>=0:C=max(C[0],mul(two,mul(B,sub(m,div(mul(b,add(a,b)),m))))[0]),C[1]
    Q=14092862 if large else 10066330
    ell=div(add(w,v),two)
    if ell[0]<=0:return False
    delta=div(C,mul(two,ell))
    e2=sub(sub(sub(sub(sub(one,square(b)),square(d)),square(m)),square(k)),square(mul(H,delta)))
    e3=root((max(0,e2[0]),e2[1]))
    ell=max(ell[0],e3[0]),min(ell[1],e3[1])
    if ell[0]<=0 or ell[1]<=0:return False
    delta=div(C,mul(two,ell))
    p=add(sub(mul(neg(a),b),mul(h,k)),mul(r,ell))
    t=add(sub(mul(m,L),mul(a,G)),mul(r,delta))
    R=div(r,ell)
    cp=add(sub(m,mul(G,add(a,mul(b,R)))),mul(mul(m,B),sub(R,one)))
    c=mul(H,(max(t[0],cp[0]),min(t[1],cp[1])))
    return add(p,c)[0]>Q

def check_angle(l,u,code,large):
    if min(l[3],l[4])<0:return False
    l,u=refine_box(l,u,large)
    a,b,m,H,G,L=zip(l,u)
    one,two=(S,S),(2*S,2*S)
    h,k,d,r2,u2,v2=project(l,u,large,True)
    r,w,v=map(root,(r2,u2,v2))
    B=sub(one,L)
    C=mul(two,sub(mul(m,B),mul(b,G)))
    if m[0]>0 and b[0]>=0:C=max(C[0],mul(two,mul(B,sub(m,div(mul(b,add(a,b)),m))))[0]),C[1]
    Q=14092862 if large else 10066330
    ell=div(add(w,v),two)
    if ell[0]<=0:return False
    delta=div(C,mul(two,ell))
    e2=sub(sub(sub(sub(sub(one,square(b)),square(d)),square(m)),square(k)),square(mul(H,delta)))
    e3=root((max(0,e2[0]),e2[1]))
    ell=max(ell[0],e3[0]),min(ell[1],e3[1])
    if ell[0]<=0 or ell[1]<=0:return False
    delta=div(C,mul(two,ell))
    t=sub(mul(m,L),mul(a,G))
    pos=add(t,mul(r,delta))
    negs=sub(t,mul(r,delta))
    return min(sub(mul(L,b),mul(a,B))[0],pos[0],negs[0])>=0

