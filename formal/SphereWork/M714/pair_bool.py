from SphereWork.M714.variation_bool import I,S,prepare
from SphereWork.M714 import project_bool as P

def pair_test(l,u,code,large,selection=None):
    a,b,m,H,G,L,h,k,d,r,w,v,q,ell,_,_=prepare(l,u,large)
    t=prepare(l,u,large,True)
    l1,u1=P.refine_box(l,u,large)
    a1,b1,m1,T,G1,L1=zip(l1,u1)
    one=(P.S,P.S)
    two=(2*P.S,2*P.S)
    c=P.mul(two,P.sub(P.mul(m1,P.sub(one,L1)),P.mul(b1,G1)))
    from SphereWork.M714.variation_bool import lift
    if m1[0]>0 and b1[0]>=0:c=max(c[0],P.mul(two,P.mul(P.sub(one,L1),P.sub(m1,P.div(P.mul(b1,P.add(a1,b1)),m1))))[0]),c[1]
    el=(ell.l//2048,ell.u//2048)
    D=lift(P.div(c,P.mul(two,el)))
    ratio=P.div((r.l//2048,r.u//2048),el)
    add,sub,mul=P.add,P.sub,P.mul
    def cut(x,y):return max(x[0],y[0]),min(x[1],y[1])
    y=mul((r.l//2048,r.u//2048),P.div(c,P.mul(two,el)))
    x=sub(mul(m1,L1),mul(a1,G1))
    cp=lift(cut(add(x,y),add(sub(m1,mul(G1,add(a1,mul(b1,ratio)))),mul(mul(m1,sub(one,L1)),sub(ratio,one)))))
    cn=lift(cut(sub(x,y),sub(sub(m1,mul(G1,sub(a1,mul(b1,ratio)))),mul(mul(m1,sub(one,L1)),add(one,ratio)))))
    eta={7:0,8:2,9:1}[code]*I(S//2,S//2)
    B=eta*G/(2*m)
    e=eta*(a+b)/(2*m)
    U=L-2*a*B
    J=m-2*b*e-H*k/m+2*d*B*H
    r1=-U/r
    v1=w*v
    v2=ell.sq()-q.sq()
    uv=I(max(v1.l,v2.l),min(v1.u,v2.u))
    if min(H.l,G.l)<0 or min(m.l,r.l,uv.l)<=0:return 'safe'
    ll=(U*ell-J*D)/(2*uv)
    gg=(J*ell-U*H.sq()*D)/(2*uv)
    C=lift(c)
    adj=C*(J-U*H.sq()*C/(2*ell.sq()))/uv
    Z=2*(U+(1-L))-4*b*B-adj
    Y=2*(1-L)-4*b*B+adj
    p=-1+L*I(S//2,S//2)+(a+2*b)*B
    j=m-h*H/(2*m)+2*B*H*d-e*a
    pi=p+r1*ell+r*ll
    pj=j+r1*H.sq()*D+r*gg
    ni=p-r1*ell-r*ll
    nj=-j+r1*H.sq()*D+r*gg
    g=[4*H*B,2*(e-H*B),2*(-e-H*B),H*(4*U),-2*H*U+2*J,-2*H*U-2*J,2*H*(2*(U+(1-L))-4*b*B-4*D*gg),2*H*(2*(1-L)-4*b*B+4*D*gg),2*(H*pi+pj),2*(H*pi-pj),2*(H*ni-nj),2*(H*ni+nj)]
    s={0:4*B,3:4*U,6:2*Z,7:2*Y}
    base=-a*b-h*k
    center=2*(b.sq()+d.sq()+m.sq()+k.sq())-1
    slope=2*C
    pairs=[(1,2,b,G,-2*B,2*e),(4,5,center,slope,-2*U,2*J),(8,9,base+r*ell,cp,2*pi,2*pj),(10,11,base-r*ell,cn,2*ni,-2*nj)]
    b1=4*(1-eta)*(a*L+2*(b*(1-L)-m*G)).pos()*(a+b+d*H/m)
    if s[7].l<=0 or t[7].u+1>=S or b1.l<0:return 'D'
    def side(i,sign):
        z=t[i]*sign
        val=0 if sign==1 else b1.l
        for n,u in s.items():
            if i!=n:val+=(u*(t[n]*sign-z).pos()).l
        for n,k,p,c,ii,jj in pairs:
            p=p*sign;c=c*sign
            if i==n:val+=(2*(g[k]*(-c).pos())).l;continue
            if i==k:val+=(2*(g[n]*c.pos())).l;continue
            if (t[n]*sign).u<=z.l and (t[k]*sign).u<=z.l:continue
            lo,hi=p-H*c,p+H*c
            v=2*(ii*(p-z)+jj*c)
            u=H*ii+jj
            a=hi-z
            if c.l<0 or u.l<0:return False
            half=a.l*u.l//H.u if a.l>0 and H.u>0 else 0
            m=v.l if z.u<=lo.l else 0 if hi.u<=z.l else half if lo.u<=z.l else min(half,v.l)
            if not (z.u<=lo.l and m<=v.l or hi.u<=z.l and m<=0 or m==0 and lo.u<=z.l or a.l>=0 and m>=0 and H.u*m<=a.l*u.l and (lo.u<=z.l or m<=v.l) or m<=0 and (m<=v.l or ii.l>=0 and jj.l>=0)):return False
            val+=m
        return val>=0
    for i,gi in enumerate(g):
        if gi.l<0 and t[7].u+1>t[i].l:return 'order'+str(i)
        if gi.u>0 and not side(i,1):
            if not side(i,-1):return 'hinge'+str(i)
            if selection is not None:selection.append(i)
    return 'pass'


