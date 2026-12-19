"""Recover parameters of good() from the original C++ without a velocity search."""
from pathlib import Path
from fractions import Fraction as F
import io,gzip,argparse,json,math,subprocess as sp,tarfile,zstandard
src=Path(__file__).resolve().parents[3]/'论文全文/cert/mirror/stationary/variation.hpp'
def program():
    s='constexpr int ntest=23;\n'+src.read_text(encoding='utf8').split('using X=')[0]
    s=s.replace('F root(const F& a){','F root(const F& a){cout<<sqrt(a.v)<<" "<<nextafter(sqrt(a.lo()),0.)<<" ";')
    s=s.replace('double guard=0;', '''for (int j=0;j<10;j++)cout<<low[j]<<" "<<high[j]<<" "<<wa[j]<<" ";
 for (int j=0;j<5;j++)cout<<slope(high[j],wa[j],ntest)<<" ";
 double guard=0;''')
    s=s.replace('for(int i=6;i<9;++i)t+=','cout<<t<<" ";for(int i=6;i<9;++i)t+=')
    s=s.replace('if(!(p<.95))','cout<<t<<" "<<p<<" ";if(!(p<.95))')
    s=s.replace('if(low[4]>low[dest])dest=4;', '''if(low[4]>low[dest])dest=4;
 cout<<guard<<" "<<dest<<" ";
 for(int i:{1,2})cout<<(high[i]+wa[i]+eps<low[dest])<<" ";''')
    return s+r"""
int main(){
 cout.precision(17);
 Box b;
 while(cin>>b.t[0]){
   for(int i=1;i<7;i++)cin>>b.t[i];
   for(auto &x:b.r)cin>>x;
   Geo o(b); assert(o.feasible(.37000000001));
   Q sys[60]; int n=good(o,sys);assert(n>0);
   cout<<n<<" "<<o.b.lo()<<" "<<o.b.hi()<<" "<<o.m.lo()<<" "<<o.m.hi()<<"\n";
   for(int i=0;i<n;i++)for(auto z:sys[i].t){
    cout<<z.v<<" "<<z.r<<" ";for(double a:z.g)cout<<a<<" ";cout<<"\n";
   }
 }
}
"""
def collect(addr,archive,exe,limit=0):
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(archive.read_bytes()))) as tar:
        ids={int(Path(t.name).stem):t for t in tar if t.name.endswith('.log')}
        rows={}
        with zstandard.open(addr,'rt') as f:
            for line in f:
                r=json.loads(line)
                if r[5]=='V' and r[6] in ids:
                    rows[r[6]]=r
                    if len(rows)==(limit or len(ids)):break
        data=''.join(' '.join(str(float.fromhex(x)) for x in r[7]+r[8])+'\n' for r in rows.values())
        out=iter(sp.check_output([str(exe.resolve())],input=data,text=True).splitlines())
        for i,r in rows.items():
            p=list(map(float,next(out).split()))
            n=int(p[64])
            assert len(p)==69,(len(p),p[:12],p[-5:])
            source=tar.extractfile(ids[i]).read().splitlines()
            assert source[0]==f'Q {n}'.encode()
            for j in range(1,n*9+1):
                v=list(map(float,next(out).split()))
                assert v==list(map(float,source[j].split())),(i,j,v,source[j])
            yield i,r,p
if __name__=='__main__':
    c=argparse.ArgumentParser()
    c.add_argument('addresses',type=Path);c.add_argument('archive',type=Path)
    c.add_argument('--zig',type=Path);c.add_argument('--limit',type=int,default=0)
    c.add_argument('--out',type=Path,required=True)
    a=c.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    path=a.out/'extract.cpp';path.write_text(program())
    exe=a.out/'extract.exe'
    sp.run(([str(a.zig),'c++'] if a.zig else ['clang++'])+['-std=c++20','-ffp-contract=off','-O2','-UNDEBUG',str(path),'-o',str(exe)],check=True)
    for i,r,p in collect(a.addresses,a.archive,exe,a.limit):
        (a.out/f'{i}.json').write_text(json.dumps([r,p]))
    print('last checked',i)
