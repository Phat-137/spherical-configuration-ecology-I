"""Extract only the previously omitted N+ test, grouped by old arithmetic shard.

From formal/, run python3 -B SphereWork/M715/np_rows.py M715.jsonl folder
after recover.py. Each row preserves the original node, orientation, witness
byte and old-shard offset. No velocity search and no other knot replay.
"""
from pathlib import Path
import argparse
import json
import subprocess
import tempfile
from contextlib import ExitStack

SOURCE = Path(__file__).resolve().parents[2] / 'witnesses/seven/M715.cpp'


def source():
    s = SOURCE.read_text(encoding='utf8')
    s = s[:s.index('L nodes=0;')]
    s = s[:s.index('    auto pure=')] + s[s.index('    // e=d'):]
    s = s.replace('if(reading&&tag>=10)return pure();', '')
    s = s.replace('if(!ok)return !reading&&pure();','if(!ok)return false;')
    s = s.replace('int tag;bool check', '''int tag,mask,branch,indexNode,offset,slot;
int speed[4];
int recv(){assert(slot<4 && (mask&(1<<slot)));return speed[slot];}
bool check''')
    a = s.index('        // At N_+')
    b = s.index('        return true;', a)
    assert 'if(at(Yh,3)' in s[a:b]
    s = s[:a] + r'''
        const L direct=at(Np);
        const L other=4*(nb*(-N[1]).pos()).l;
        const L order=min({Y.l,Yl.l,Pm.l})-Np.h;
        // Match the original short circuit: do not evaluate the complementary
        // expression outside its order domain.
        const L alt=order<0 ? -1 :
          (B1-Np*B0+2*D1*(Np-D).pos()+4*B*(Np+a).pos()+4*nb*N[1].pos()).l;
        assert((order>=0 && alt>=0) || direct+other>=0);
        cout<<branch<<" "<<indexNode<<" "<<offset<<" "<<slot<<" "<<speed[slot]
            <<" "<<e<<" "<<t<<" "<<direct<<" "<<other<<" "<<order<<" "<<alt;
        for(I u:{H,B,B0,B1,Np,Nm,N[1],nb,D1,D,a,Y,Yl,Pm})
          cout<<" "<<u.l<<" "<<u.h;
        cout<<"\n";
        offset+=1+(t<0);
''' + s[b:]
    s = s.replace('if((sp*pc).h<0||(sy*C).h<0)continue;', '''
        slot=(sp>0?2:0)+(sy>0?1:0);
        bool active=(sp*pc).h>=0&&(sy*C).h>=0;
        assert(active==bool(mask&(1<<slot)));
        if(!active)continue;''')
    assert 'pure()' not in s
    return s + r'''
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  tag=2;reading=true;
  while(cin>>branch>>indexNode>>offset>>mask){
    broad=branch;Box b;
    for(I& u:b){L l,h;assert(cin>>l>>h);u=I(l,h);}
    for(int i=0;i<4;i++)if(mask&(1<<i))assert(cin>>speed[i]);
    picked.clear();assert(check(b));assert(int(picked.size())==__builtin_popcount(mask));
  }
  assert(cin.eof());
}
'''


def export(path, out, shard):
    out.mkdir(exist_ok=True,parents=True)
    count=0
    with tempfile.TemporaryDirectory() as folder, ExitStack() as stack:
        root=Path(folder)
        (root/'np.cpp').write_text(source(),encoding='utf8')
        subprocess.run(['clang++','-O2','-std=c++20','-UNDEBUG','np.cpp','-o','np'],cwd=root,check=True)
        files={}
        with path.open() as data:
            for row in data:
                branch,node,tag,box,vel,mask,ref=json.loads(row)
                if tag!=2 or (shard is not None and shard!=ref[0]):
                    continue
                j,offset,length=ref
                assert mask.bit_count()==len(vel) and len(vel)<=length<=2*len(vel)
                if j not in files:
                    files[j]=stack.enter_context((root/f'{j}.txt').open('w+'))
                print(branch,node,offset,mask,*[v for pair in box for v in pair],*vel,file=files[j])
                count+=len(vel)
        assert files and (shard is not None or count==377440)
        for j,f in files.items():
            f.seek(0)
            dest=out/f'{j}.np'
            with dest.open('w') as rows:
                subprocess.run([str(root/'np')],stdin=f,stdout=rows,check=True)
            print(j,dest)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--shard',type=int)
    args=p.parse_args()
    export(args.path,args.out,args.shard)

