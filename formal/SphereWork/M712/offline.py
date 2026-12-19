"""Offline route selection on the original fixed M712 tree. No Lean replay."""
import argparse,hashlib,lzma,subprocess,tarfile
from pathlib import Path

def select(src):
    s=src.read_text()
    def insert(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    insert('return max(sum.l,nat.l);','route::naturalChosen=nat.l>=sum.l; return max(sum.l,nat.l);')
    insert('struct Line{',Path(__file__).with_name('route.inc').read_text()+'\nstruct Line{')
    insert('if(slope.l>=0){powMax','if(slope.l>=0){route::emit(zn,slope.l,intercept.l,n,0);powMax')
    insert('assert((times(slope,last)','route::emit(zn,slope.l,intercept.l,n,last);assert((times(slope,last)')
    insert('assert(test(b)==c);','route::node=nn;if(c!=1)route::initBox(b,c);assert(test(b)==c);')
    insert('void original(){ prepare();','void original(){ prepare();route::reference();')
    insert('printf("PASS nodes=', '''cerr<<"failed="<<route::failed<<" badtags="<<route::badtags<<" total="<<route::rows<<" routes";
 for(auto x:route::types)cerr<<" "<<x;
 cerr<<"\\n";
 if(route::failed||route::badtags||route::types[2]||route::types[3]||route::rows!=1046340)return 3;
 printf("PASS nodes=''')
    return s

def pack(out):
    from contextlib import ExitStack
    with ExitStack() as stack:
        writers=[stack.enter_context((out/f'rows{i}').open('wb')) for i in range(36)]
        flags=[bytearray() for _ in range(36)]
        loads=[0]*36
        last=0
        with (out/'routes.txt').open() as f:
            for line in f:
                node,mode,s,c,n,u,k,v=map(int,line.split())
                if node!=last:
                    assert node>last
                    last=node
                    idx=min(range(36),key=loads.__getitem__)
                data=(f'chord {s} {c} {n} {k} {u} {v}\n' if k else f'tail {s} {c} {n} {u}\n')
                writers[idx].write(f'{node} 8 {data}'.encode())
                loads[idx]+=len(data)
                assert mode in (0,1)
                flags[idx].append(mode)
    assert sum(map(len,flags))==1046340
    for i in range(36):
        p=out/f'rows{i}'
        with tarfile.open(out/f'{i}.tgz','w:gz',compresslevel=2) as f:
            f.add(p,'./rows')
        p.unlink()
        (out/f'{i}.bits').write_bytes(flags[i])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--cxx',default='g++')
    cli.add_argument('--pack-only',action='store_true')
    cli.add_argument('--prepare-only',action='store_true')
    args=cli.parse_args()
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if args.pack_only:
        pack(out)
        raise SystemExit
    src=Path(__file__).resolve().parents[2]/'witnesses/seven/M712.cpp'
    raw=lzma.decompress(src.with_suffix('.tree.xz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==src.with_suffix('.txt').read_text().split()[2]
    (out/'tree.bin').write_bytes(raw)
    (out/'scan.cpp').write_text(select(src),encoding='utf8')
    if not args.prepare_only:
        subprocess.run([args.cxx,'-O3','-std=c++20','-UNDEBUG','scan.cpp','-o','scan'],cwd=out,check=True)
        subprocess.run(['./scan','read','tree.bin'],cwd=out,check=True)
        pack(out)

