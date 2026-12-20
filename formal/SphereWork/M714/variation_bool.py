"""Mirrors Dispatch.select on M714 codes 7..16, no search."""
from math import isqrt
from . import project_bool as P
S=2**36

class I:
    __slots__=('l','u')
    def __init__(self,l,u): self.l,self.u=l,u
    def __neg__(self):return I(-self.u,-self.l)
    def __add__(self,b):
        if isinstance(b,int):return I(self.l+b*S,self.u+b*S)
        return I(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,int):return I(self.l*b,self.u*b) if b>=0 else I(self.u*b,self.l*b)
        v=self.l*b.l,self.l*b.u,self.u*b.l,self.u*b.u
        return I(min(v)//S,-(-max(v)//S))
    __rmul__=__mul__
    def __truediv__(self,b):return self*I(S*S//b.u,-(-S*S//b.l))
    def sq(self):return I(max(0,self.l,-self.u)**2//S,-(-max(abs(self.l),abs(self.u))**2//S))
    def pos(self):return I(max(0,self.l),max(0,self.u))
    def sqrt(self):return I(isqrt(max(0,self.l*S)),1+isqrt(max(0,self.u*S)))

def lift(t):return I(t[0]*2048,t[1]*2048)

def prepare(l,u,large,sharp=False):
    l,u=P.refine_box(l,u,large)
    a,b,m,H,G,L=zip(l,u)
    one,two=(P.S,P.S),(2*P.S,2*P.S)
    h,k,d,r2,u2,v2=P.project(l,u,large,True)
    r,t,v=map(P.root,(r2,u2,v2))
    C=P.mul(two,P.sub(P.mul(m,P.sub(one,L)),P.mul(b,G)))
    if m[0]>0 and b[0]>=0:C=max(C[0],P.mul(two,P.mul(P.sub(one,L),P.sub(m,P.div(P.mul(b,P.add(a,b)),m))))[0]),C[1]
    ell=P.div(P.add(t,v),two)
    if ell[0]<=0:raise ValueError
    delta=P.div(C,P.mul(two,ell))
    e2=P.sub(P.sub(P.sub(P.sub(P.sub(one,P.square(b)),P.square(d)),P.square(m)),P.square(k)),P.square(P.mul(H,delta)))
    e3=P.root((max(0,e2[0]),e2[1]))
    ell=max(ell[0],e3[0]),min(ell[1],e3[1])
    if ell[0]<=0 or ell[1]<=0:raise ValueError
    q=P.mul(H,P.div(C,P.mul(two,ell)))
    w=P.sub(P.mul(h,m),P.mul(a,d))
    y=P.mul(r,q)
    if sharp:
        def cut(a,b):return max(a[0],b[0]),min(a[1],b[1])
        add,sub,mul,sq=P.add,P.sub,P.mul,P.square
        B=sub(one,L)
        ratio=P.div(r,ell)
        v0=sub(mul(m,L),mul(a,G))
        v1=mul(r,P.div(C,mul(two,ell)))
        pc=mul(H,cut(add(v0,v1),add(sub(m,mul(G,add(a,mul(b,ratio)))),mul(mul(m,B),sub(ratio,one)))))
        nc=mul(H,cut(sub(v0,v1),sub(sub(m,mul(G,sub(a,mul(b,ratio)))),mul(mul(m,B),add(one,ratio)))))
        X,Y=add(b,d),sub(b,d)
        A=sub(mul(P.neg(a),b),mul(h,k))
        pt,nt=add(A,mul(r,ell)),sub(A,mul(r,ell))
        ax=add(mul(P.neg(a),X),mul(h,sub(m,k)))
        ay=sub(mul(P.neg(a),Y),mul(h,add(m,k)))
        uv=cut(mul(t,v),sub(sq(ell),sq(q)))
        z=add(sub(sub(sq(b),sq(d)),sq(m)),sq(k))
        avg=sub(mul(two,add(add(add(sq(b),sq(d)),sq(m)),sq(k))),one)
        tg=mul(mul(two,H),C)
        return tuple(map(lift,(P.neg(a),X,Y,sub(one,mul(two,r2)),
            cut(sub(one,mul(two,v2)),add(avg,tg)),cut(sub(one,mul(two,u2)),sub(avg,tg)),
            cut(sub(one,mul(two,add(add(sq(d),sq(m)),sq(q)))),add(z,uv)),
            cut(add(P.neg(one),mul(two,add(add(sq(b),sq(k)),sq(q)))),sub(z,uv)),
            cut(add(pt,pc),add(ax,mul(r,t))),cut(sub(pt,pc),add(ay,mul(r,v))),
            cut(add(nt,nc),sub(ax,mul(r,t))),cut(sub(nt,nc),sub(ay,mul(r,v))))))
    return tuple(map(lift,(a,b,m,H,G,L,h,k,d,r,t,v,q,ell,P.add(w,y),P.sub(w,y))))

def frame(a,b,m,h,k,d,A,B,M,J,K,D):
    zero=I(0,0)
    pts=[(I(S,S),zero,zero)]
    vel=[(zero,zero,zero)]
    for x,y,i,j in ((-a,h,-A,J),(b+d,m-k,B+D,M-K),(b-d,-m-k,B-D,-M-K)):
        r=(1-x.sq()-y.sq()).sqrt()
        if r.l<=0:raise ValueError
        dr=-(x*i+y*j)/r
        pts.extend([(x,y,r),(x,y,-r)])
        vel.extend([(i,j,dr),(i,j,-dr)])
    def dot(x,y):return sum(i*j for i,j in zip(x,y))
    edges=((0,1),(0,3),(0,5),(1,2),(5,6),(3,4),(3,5),(3,6),(1,3),(1,5),(1,4),(1,6))
    return [(1 if 3<=n<=5 else 2)*(dot(vel[i],pts[j])+dot(pts[i],vel[j])) for n,(i,j) in enumerate(edges)]

def check(l,u,code,large,lower=False,sharp=False,selection=None):
    if code<7 or code>16 or min(l[3],l[4])<0:return False
    try:
        a,b,m,H,G,L,h,k,d,r,w,v,q,ell,pc,nc=prepare(l,u,large)
        X,Y=b+d,b-d
        pp,np=-a*b-h*k+r*ell,-a*b-h*k-r*ell
        t=[-a,X,Y,1-2*r.sq(),1-2*v.sq(),1-2*w.sq(),1-2*(d.sq()+m.sq()+q.sq()),-1+2*(b.sq()+k.sq()+q.sq()),pp+pc,pp-pc,np+nc,np-nc]
        if sharp:t=prepare(l,u,large,True)
        xx,yy=1+2*a.sq()+4*(b.sq()+d.sq()),2*h.sq()+4*(m.sq()+k.sq())
        zz=7-xx-yy
        xy=-2*a*h+4*(d*m-b*k)
        if 10<=code<=15:
            if min(r.l,w.l,v.l)<=0:return False
            A,B,M=[I(i*S,i*S) for i in ((0,0,-1),(0,1,0),(0,1,-1),(1,0,0),(2,1,0),(2,1,-1))[code-10]]
            s=(1-2*a+4*b)*(4*B-2*A)
            f=2*(xx-zz)*(a*A+2*b*B)+4*(yy-zz)*m*M+xy*(4*(d*M-k*B)-2*h*A)
            dr=-a*A/r
            du=-(X*B+(m-k)*M)/w
            dv=-(Y*B+(m+k)*M)/v
            gx,gy=-A*X-a*B+h*M,-A*Y-a*B-h*M
            gu,gv=dr*w+r*du,dr*v+r*dv
            dz=4*q*(dv-du)
            g=[-2*A,2*B,2*B,4*a*A,4*(Y*B+(m+k)*M),4*(X*B+(m-k)*M),-8*m*M+dz,8*b*B-dz,2*(gx+gu),2*(gy+gv),2*(gx-gu),2*(gy-gv)]
        else:
            if m.l<=0:return False
            half=I(S//2,S//2)
            zero=I(0,0)
            if code==16:
                vec=zero,zero,-half,zero,half,zero
                s=4*(2*k-h)
                xy.u=min(xy.u,0)
                f=2*((zz-yy)*(m-k)-xy*X)
            else:
                eta=half*{7:0,8:2,9:1}[code]
                beta=eta*G/(2*m)
                vec=-2*H*beta,-H*beta,-H/(2*m),I(S,S),half,eta*(a+b)/(2*m)
                s=zero
                f=4*H*(1-eta)*(a*L+2*(b*(1-L)-m*G)).pos()*(a+b+d*H/m)
            if code==16 and lower:
                if w.l<=0:return False
                s=s.pos()
                y=m-k
                du=y/w
                g=[zero]*5+[-4*y,2*(m+k+v*du),2*(m+k-v*du),2*(-h+r*du),zero,2*(-h-r*du),zero]
            else:g=frame(a,b,m,h,k,d,*vec)
        if code==8:
            if g[7].l<=0 or t[7].u+1>=S or any(gi.l<0 and ti.l<t[7].u+1 for gi,ti in zip(g,t)):return False
        elif s.l<0 or (s+f).l<=0:return False
        for i,gi in enumerate(g):
            if gi.u<=0:continue
            if sum((gj*(t[j]-t[i]).pos()).l for j,gj in enumerate(g) if i!=j)>=0:continue
            if (f-s*t[i]).l+sum((gj*(t[i]-t[j]).pos()).l for j,gj in enumerate(g) if i!=j)<0:return False
            if selection is not None:selection.append(i)
        return True
    except (ZeroDivisionError,ValueError):return False
