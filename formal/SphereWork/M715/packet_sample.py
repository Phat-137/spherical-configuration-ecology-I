"""Generate the supplemental paired-edge data for a limited sample of M715.
Run from formal/ using an input JSONL produced by recover.py. No search:
the four slots and selected speed bytes are read in their original order.
"""
import argparse
import json
from pathlib import Path
import tempfile
import subprocess
from itertools import islice
import np_rows


def source():
    src = np_rows.source()
    a = src.index("        cout<<branch")
    b = src.index("        offset+=",a)
    return src[:a] + r"""
        cout<<branch<<" "<<indexNode<<" "<<offset<<" "<<slot<<" "<<speed[slot];
        auto outI=[](I t){ cout<<" "<<t.l<<" "<<t.h; };
        for(I u:{H,B,B0,B1,Np,Nm,N[1],nb,D1,D,a,Y,Yl,Pm}) outI(u);
        for(I u:{I(e),X,Yh,Pp,Z,w0,W1,yb,pb}) outI(u);
        outI(H);
        for(auto t:{X0,Y0,P})for(auto u:t)outI(u);
        for(I u:{Z,Z1,w0,W1})outI(u);
        auto record=[&](I w,int skip){
            cout<<" "<<(skip==1?0:lower(X0,w))
                <<" "<<(skip==2?0:lower(Y0,w))
                <<" "<<(skip==3?0:lower(P,w));
        };
        record(X,1);record(Yh,2);record(Pp,3);record(Z,0);
        if(t<0)record(w0,0);else cout<<" 0 0 0";
        record(Np,0);
        cout<<" "<<direct<<" "<<other<<" "<<order<<" "<<alt<<"\n";
""" + src[b:]


def encode(row):
    b,node,t,box,p,mask,ref=row
    assert t==2
    return ' '.join(map(str,[b,node,ref[1],mask,*[x for pair in box for x in pair],*p]))


def literal(row):
    it=iter(map(int,row.split()))
    b,node,offset,slot,code=(next(it) for _ in range(5))

    def pack(q):
        return "⟨"+",".join(map(str,q))+"⟩"

    def chunk(n):
        return pack(next(it) for _ in range(n))

    def boxes(n):
        return [chunk(2) for _ in range(n)]

    ni=pack(boxes(14))
    oi=pack([ni,*boxes(9)])
    at=pack([*boxes(1),*[pack(boxes(4)) for _ in range(3)],*boxes(4)])
    w=pack([oi,at,*[chunk(3) for _ in range(6)],*[next(it) for _ in range(4)]])
    assert not list(it)
    return f"def sample_{b}_{node}_{slot} : Witness := {w}\nexample : sample_{b}_{node}_{slot}.test = true := by decide +kernel\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",type=Path)
    parser.add_argument("--limit",type=int,default=1)
    parser.add_argument("--zig",type=Path)
    args=parser.parse_args()
    if args.path.name.endswith(".zst"):
        import zstandard
        f=zstandard.open(args.path,"rt")
    else:
        f=args.path.open()
    with f:
        rows=(encode(row) for row in map(json.loads,f) if row[2]==2)
        text="\n".join(islice(rows,args.limit))+"\n"
    with tempfile.TemporaryDirectory() as folder:
        root=Path(folder)
        (root/"sample.cpp").write_text(source(),encoding="utf8")
        cmd=[str(args.zig),"c++"] if args.zig else ["clang++"]
        subprocess.run(cmd+["-O0","-std=c++20","-UNDEBUG","sample.cpp","-o","sample"],cwd=root,check=True)
        result=subprocess.run([str(root/"sample")],input=text,text=True,capture_output=True,check=True)
    print("import SphereWork.M715.Witness\nopen Sphere.M715\nset_option maxHeartbeats 6000000")
    for line in result.stdout.splitlines():
        print(literal(line))


if __name__=="__main__":
    main()
