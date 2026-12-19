"""Emit independent Lean subtree modules and a bottom-up join, from formal/.

python -B SphereWork/M712/offline.py --out prep712
python -B SphereWork/M712/batches.py --map M712.jsonl.zst --inputs prep712 --out generated --part 0 --parts 18
python -B SphereWork/M712/batches.py --map M712.jsonl.zst --inputs inputs --out generated --join

Unpack the original core, out/CertM712*.olean and Geometry/M712Leaf*.olean
as described in witnesses/replay/Links.md. The source names below are flat
modules in --out. Compile there with the verified out/, parent of Geometry/,
formal cache and mathlib on LEAN_PATH. --join requires only the map, tree
and all compiled leaf batches. It emits joins in compilation order.
"""
import argparse, hashlib, json, lzma, sys, tarfile
from pathlib import Path
from functools import lru_cache
from center_z import as_lean

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'witnesses/replay'))
from index_shard import projection

def lines(path):
    if path.suffix == '.zst':
        import zstandard
        fd=zstandard.open(path,'rt')
    else:
        fd=path.open()
    with fd:
        for line in fd:
            yield json.loads(line)

def boxstr(box):
    return '!'+str(list(map(tuple,box)))

def header(imports):
    return '\n'.join('import '+m for m in sorted({'SphereWork.M712.CosGrid',*imports}))+'''
open Sphere.Tasks Sphere.M712Bridge Sphere.M712Bridge.Fx
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace Sphere.M712Bridge.Fx.Generated
'''

def decl(i,box,body):
    return f'theorem leaf{i} : Closed {boxstr(box)} := {body}\n'

def join_decl(i,box,axis,u,l):
    return decl(i,box,f'combine {axis} leaf{u} leaf{l} (by decide +kernel)')

def inputs(path):
    @lru_cache(None)
    def load(i):
        p=path/f'{i}.tgz'
        if not p.exists():p=path/f'M712-{i}.tgz'
        with tarfile.open(p,'r:gz') as arc:
            return arc.extractfile('./rows').read().splitlines()
    @lru_cache(None)
    def bits(i):
        data=(path/f'{i}.bits').read_bytes()
        assert len(data)==len(load(i))
        return data
    def route(ptr):
        i,start,n=ptr
        r=bits(i)[start:start+n]
        assert len(r)==n and set(r)<={0,1}
        return '['+','.join('true' if bit else 'false' for bit in r)+']'
    load.route=route
    return load

def extract(load,node,ptr):
    shard,start,num=ptr
    data=load(shard)
    tests=[]
    mods=set()
    terms=[]
    n=3
    for j in range(start,start+num):
        ix,code,op,*args=data[j].decode().split()
        assert int(ix)==node and code=='8' and int(args[2])==n
        assert op==('tail' if j+1==start+num else 'chord')
        if op=='chord':
            assert int(args[3])>=n
            n=int(args[3])+1
        tests.append([op,*args])
        m=f'CertM712B{shard}P{j//2048*2048}'
        mods.add(m)
        group=j//32*32
        proof=projection(f'{m}.test{group%2048}',min(32,len(data)-group),j%32)
        terms.append('('+proof+')')
    pr=terms.pop()
    while terms:pr='⟨'+terms.pop()+', '+pr+'⟩'
    return tests,mods,pr

def generate(args):
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    load=inputs(args.inputs)
    if args.smoke:
        for _,i,c,b,_,_,p in lines(args.map):
            if i!=args.smoke:continue
            assert c==8
            data,_,_=extract(load,i,p)
            w=as_lean(b,data)
            src=header([])+f'def ws : Windows := {w}\ntheorem example{i} (ar : Arithmetic 2 ws) : Closed {boxstr(b)} := Shared.bySharedJet {load.route(p)} ws ar (by decide +kernel)\nend Sphere.M712Bridge.Fx.Generated\n'
            (out/'Sample712.lean').write_text(src,encoding='utf8')
            return
        raise ValueError('sample not found')
    raw=lzma.decompress((ROOT/'witnesses/seven/M712.tree.xz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==(ROOT/'witnesses/seven/M712.txt').read_text().split()[2]
    it=iter(lines(args.map))
    pos=node=geo=0
    # Prefix parse the original traversal. A batch is a full subtree, with
    # cost = number of old arithmetic rows plus one per geometric leaf.
    ends={}
    def scan():
        nonlocal pos,node
        node+=1
        i=node
        c=raw[pos];pos+=1
        if c>=100:
            cost=scan()+scan()
        else:
            branch,idx,tag,_,payload,_,ref=next(it)
            assert (branch,idx,tag)==(0,i,c) and bool(ref)==(c==8)
            assert raw[pos:pos+len(payload)]==bytes(payload)
            pos+=len(payload)
            cost=ref[2] if ref else 1
        if cost>args.size and c>=100:ends[i]=cost
        return cost
    scan()
    assert node==529075 and pos==len(raw) and next(it,None) is None
    it=iter(lines(args.map))
    pos=node=0
    counter=0
    plan=[]
    if args.zstd:
        import zstandard
        compressor=zstandard.ZstdCompressor(level=5)
    def emit(name,imports,code):
        path=out/(name+'.lean')
        source=header(imports)+''.join(code)+'end Sphere.M712Bridge.Fx.Generated\n'
        if args.zstd:
            path.with_suffix('.lean.zst').write_bytes(compressor.compress(source.encode()))
        else:
            path.write_text(source,encoding='utf8')
        plan.append(name)
    # Coalesce postorder joins to avoid starting Lean once per fork.
    pending=[]
    needs=set()
    def flush():
        if pending:
            emit('Join712P'+str(len(plan)),needs,pending)
            pending.clear()
            needs.clear()
    def walk(box,chunk=None):
        nonlocal pos,node,geo,counter
        node+=1
        i=node
        c=raw[pos];pos+=1
        own=chunk is None and i not in ends
        name=f'Sub712N{i}'
        if own:
            chunk=(set(['SphereWork.Shard']),[]) if not args.join and counter%args.parts==args.part else False
            counter+=1
        if c>=100:
            axis=c-100
            a,b=box[axis];mid=(a+b)//2
            assert a<mid<b
            u,mu=walk(box[:axis]+[(mid,b)]+box[axis+1:],chunk)
            l,ml=walk(box[:axis]+[(a,mid)]+box[axis+1:],chunk)
            if chunk:
                chunk[1].append(join_decl(i,box,axis,u,l))
            elif chunk is None:
                name=f'Join712N{i}'
                if args.join:
                    name='Join712P'+str(len(plan))
                    needs.update({mu,ml}-{name})
                    pending.append(join_decl(i,box,axis,u,l))
                    if len(pending)>=192:flush()
        else:
            _,idx,tag,b,payload,_,ptr=next(it)
            pos+=len(payload)
            assert idx==i and tag==c and list(map(tuple,b))==box
            if chunk:
                mods,src=chunk
                if c==1:
                    mods.add(f'Geometry.M712Leaf{geo//256}')
                    proof=f'oldOutside (@geo0_{i})'
                elif c==8:
                    rows,imports,pr=extract(load,i,ptr)
                    assert list(map(int,[r[4] for r in rows[:-1]]))==payload
                    mods.update(imports)
                    proof=f'Shared.bySharedJet {load.route(ptr)} {as_lean(box,rows)} {pr} (by decide +kernel)'
                else:
                    assert c in (3,4,5)
                    proof=f'byTightTag {c} (by decide +kernel)'
                src.append(decl(i,box,proof))
            if c==1:geo+=1
        if own and chunk:emit(name,*chunk)
        return i,name
    _,root=walk([(0,2**39)]*3+[(0,2**40)]*3)
    if args.join:
        flush()
        emit('Final712',{root,'SphereProofs.M121','SphereProofs.M122'},['''theorem verified : M320 → M711 → M430 → M432 → M712 := by
  intro href bal _ _
  exact finish leaf1 (Sphere.Proofs.verifiedM122 Sphere.Proofs.verifiedM121) href bal
#print axioms verified
'''])
    key='join' if args.join else str(args.part)
    (out/f'plan712-{key}.json').write_text(json.dumps(plan),encoding='utf8')
    print('Total subtrees',counter,'modules generated',len(plan))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--map',type=Path,required=True)
    cli.add_argument('--inputs',type=Path,default=Path('inputs'))
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--size',type=int,default=512)
    cli.add_argument('--parts',type=int,default=1)
    cli.add_argument('--part',type=int,default=0)
    cli.add_argument('--zstd',action='store_true')
    cli.add_argument('--join',action='store_true')
    cli.add_argument('--smoke',type=int)
    args=cli.parse_args()
    if not 0<=args.part<args.parts or args.size<1 or not __debug__:cli.error('invalid partition or disabled asserts')
    generate(args)

