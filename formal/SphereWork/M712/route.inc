// Mirror the directed integer rounding of JetError, Linear and Tight.
// This is an untrusted route selector. Lean checks the resulting single route.
#include <map>
namespace route {
long long node=0, rows=0, failed=0, badtags=0, types[4]={};
ofstream stream("routes.txt");
map<I,R> cache;
R cp1(I x){
 auto p=cache.find(x);if(p!=cache.end())return p->second;
 return cache[x]=cosTaylor(R(3454217652260,3454217652456)*R(x));
}
R cr(R x){
 I l=max({0LL,x.l,-x.h}),h=norm1(x);assert(h<=2*S);
 return {h<=S?cp1(h).l:l>=S?cp1(2*S-l).l:-S,cp1(min(l,2*S-h)).h};
}
R sr(R x){return cr(R(S/2)-x);}
R absR(R x){return {max({0LL,x.l,-x.h}),norm1(x)};}
R trim(R x){return {max(-S,x.l),min(S,x.h)};}
struct A { R box,cen,rad;int d[6]; };
A arc(Box b,int i,int j=-1,int sign=1,I off=0){
 A r={};r.box=off;r.cen=off;
 if(i>=0){r.box=r.box+b[i];r.cen=r.cen+R(mid(b[i]));++r.d[i];}
 if(j>=0){r.box=r.box+times(b[j],sign);r.cen=r.cen+times(R(mid(b[j])),sign);r.d[j]+=sign;}
 r.rad=absR(R(3454217652260,3454217652456)*(r.box-r.cen));return r;
}
struct Trig{R c,s; Trig turn() const{return {-s,c};}};
Trig trig(R i){return {cr(i),sr(i)};}
R dot(int s,int t,Trig v,Trig w,Trig u){return times(v.c,t)*w.c*u.c+times(v.s,s)*w.s;}
struct Data {R nat[12],val[12],g[12][6],delta[6];} D;
void jet(int l,int s,int t,A v,A w,A u){
 Trig a=trig(v.cen),b=trig(w.cen),c=trig(u.cen);
 R dv=dot(s,t,a.turn(),b,c),dw=dot(s,t,a,b.turn(),c),du=dot(0,t,a,b,c.turn());
 for(int j=0;j<6;j++)D.g[l][j]=times(dv,v.d[j])+times(dw,w.d[j])+times(du,u.d[j]);
 Trig V=trig(v.box),W=trig(w.box),U=trig(u.box);
 R P=min(S,max(0LL,dot(s,t,V,W,U).h)),Q=max(0LL,dot(0,t,V,W,U).h);
 R C=ab(dot(s,t,V.turn(),W.turn(),U)),F=ab(dot(0,t,V.turn(),W,U.turn())),G=ab(dot(0,t,V,W.turn(),U.turn()));
 R x=v.rad,y=w.rad,z=u.rad;
 R err=divi((x*x+y*y)*P+z*z*Q,2)+x*y*C+x*z*F+y*z*G;
 D.val[l]=dot(s,t,a,b,c)-err;
}
R table[N+1];
void reference(){
 R a(-868917905282,-868917905281),r(673726571758,673726571763);
 R b(159581045696,159581045697),m(839765876961,839765876962),z(691558371617,691558371626);
 R f[]={a,b,b,a*a-r*r,b*b+m*m-z*z,b*b+m*m-z*z,a*b+r*z,a*b+r*z,b*b-m*m+z*z,a*b-r*z,a*b-r*z,b*b-m*m-z*z};
 for(int i=0;i<12;i++){
   R x=mult*(R(S)+f[i]),p(S);
   for(int n=1;n<=N;n++){p=p*x;table[n]=table[n]+times(p,wt[i]);}
 }
}
void initBox(Box b,int code){
 R c[3],s[3],y[3];A zero=arc(b,-1);
 for(int j=0;j<6;++j) D.delta[j]=R(3454217652260,3454217652456)*(b[j]-R(mid(b[j])));
 for(int i=0;i<3;i++){
  c[i]=cr(b[i]);s[i]=sr(b[i]);y[i]=times(c[i]*sr(b[i+3]),i==2?-1:1);
  D.nat[i]=times(c[i]*cr(b[i+3]),i==0?-1:1);
  D.nat[i+3]=cr(b[i]+b[i]);
  if(code==8){
   jet(i,0,i==0?-1:1,arc(b,i),arc(b,i+3),zero);
   jet(i+3,0,1,arc(b,i,i),zero,zero);
  }
 }
 for(int j=0;j<3;j++){
  int i=leftIndex[j],k=rightIndex[j];
  A g=arc(b,psi[j],phi[j],j==1?-1:1,j==2?-S:0);
  R a=(-cr(trim(g.box)))*c[i]*c[k],v=s[i]*s[k];
  D.nat[6+j]=a+v; D.nat[9+j]=a-v;
  if(code==8){
   jet(6+j,1,-1,arc(b,i),arc(b,k),g);
   jet(9+j,-1,-1,arc(b,i),arc(b,k),g);
  }
 }
 if(code==8)return;
 R *t=D.nat;
 R A=-t[0],B=divi(t[1]+t[2],2),M0=divi(y[1]-y[2],2),H=y[0],K=-divi(y[1]+y[2],2),D0=divi(t[1]-t[2],2);
 auto inside=[&](int a,int b,int m,int h,int r){
  return A.l*1000>=a*S&&B.l*1000>=b*S&&M0.l*1000>=m*S&&H.h*1000<=h*S&&norm1(D0)*1000<=r*S&&norm1(K)*1000<=r*S;
 };
 I side=-S;for(int i=0;i<12;i++)if(i!=3)side=max(side,t[i].h);
 bool ok=code==3?max(t[3].h,side)*1000<=300*S&&inside(620,0,550,260,200):
 code==4?t[3].h*1000<=520*S&&side*1000<=420*S&&inside(700,70,620,160,120)&&A.h*1000<=870*S&&B.h*1000<=280*S&&M0.h*1000<=800*S:
 ((t[0].h<=t[2].l&&t[1].h<=t[2].l&&H.h<2*K.l)||(t[1].l>t[2].h&&K.h<0)||
 (D0.l>0&&H.l>2*K.h&&(M0*D0-K*(A+B)).l>0&&t[0].h<=t[2].l)||
 ((H*B-A*K).l>0&&(A*M0+H*D0).l>0&&t[6].l>t[7].h&&t[9].l>t[10].h));
 if(!ok){if(++badtags<10)cerr<<"tag "<<node<<" "<<code<<"\n";}
}
R pw[12];
int prev; bool naturalChosen;
void emit(R *z,I origS,I origC,int n,int k){
 if(n==3||n==12){prev=0;for(auto& x:pw)x=S;}
 R nat,lin,intc,g[6];
 for(int i=0;i<12;i++){
  for(int j=prev;j<n-1;j++)pw[i]=pw[i]*z[i];
  auto m=pw[i];
  nat=nat+times(m*(mult*(R(S)+trim(D.nat[i]))-R(S)),wt[i]);
  lin=lin+times(m*(mult*(R(S)+D.val[i])-R(S)),wt[i]);
  intc=intc+times(m*(R(S)-times(z[i]-R(S),n-1)),wt[i]);
  for(int j=0;j<6;j++)g[j]=g[j]+times(m*mult*D.g[i][j],wt[i]);
 }
 prev=n-1;
 for(int j=0;j<6;j++)lin=lin+g[j]*D.delta[j];
 I p=table[n].h,q=k?table[k].h:0;
 auto valid=[&](I slope){return n*slope+intc.l>p&&(k?k*slope+intc.l>q:slope>=0);};
 bool natural=naturalChosen;
 if(!valid(natural?nat.l:lin.l)){
   if(++failed<16)cerr<<"FAIL "<<node<<" "<<n<<" "<<k<<" "<<origS<<" "<<nat.l<<" "<<lin.l<<" "<<origC<<" "<<intc.l<<" "<<p<<"\n";
 }
 I delta=(natural?nat.l:lin.l)-origS,offset=intc.l-origC;
 bool reuse=n*delta+offset>=p-tot[n].h && (!k || k*delta+offset>=q-tot[k].h);
 int route=(!natural)+2*(!reuse);
 ++types[route];++rows;
 stream<<node<<" "<<route<<" "<<origS<<" "<<origC<<" "<<n<<" "<<tot[n].h<<" "<<k<<" "<<(k?tot[k].h:0)<<"\n";
}
}

