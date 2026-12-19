"""Generate flat M714 Lean verification modules; the input tree fixes every choice."""
import argparse, json
from pathlib import Path
from offline import tree, roots, children

def generate(args):
    import zstandard
    raw=tree()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    routes=iter((args.inputs/'routes714.txt').read_text().splitlines())
    pos=0
    plan=[]
    costs=[0]*args.parts
    sizes={}
    ends={}
    with zstandard.open(args.map,'rt') as f:
        def scan(branch,box):
            nonlocal pos
            code=raw[pos];pos+=1
            i=pos
            if code>=100:
                cost=sum(scan(branch,child) for child in children(box,code-100))
            else:
                b,j,c,actual,payload,mask,ptr=json.loads(next(f))
                if (b,j,c)!=(branch,i,code) or list(map(tuple,actual))!=box or payload or mask or bool(ptr)!=(code>=7):
                    raise ValueError(f'invalid source map at {i}')
                parts=next(routes).split()
                node,side,key,geo=map(int,parts[:4])
                if (node,side,key)!=(i,branch,code):raise ValueError(f'invalid route at {i}')
                ends[i]=geo,parts[4],int(parts[5])
                cost=1 if geo>=0 else (2 if code<=6 else 9 if code in (7,8,9) else 6)
            sizes[i]=cost
            return cost
        for branch,box in enumerate(roots()):scan(branch,box)
        if pos!=len(raw) or next(f,None) is not None or next(routes,None) is not None:raise ValueError('tree bounds')
    pos=0
    pending=[]
    deps=set()
    def emit(name,deps,decls):
        imports=sorted({'SphereWork.M714.Directed'}|deps)
        text=''.join('import '+x+'\n' for x in imports)+'''
namespace Sphere.M714Work.Generated
open Sphere.Tasks
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option linter.unusedVariables false
''' + ''.join(decls)+'end Sphere.M714Work.Generated\n'
        (out/(name+'.lean')).write_text(text,encoding='utf8')
        plan.append(name)
    def flush():
        if pending:
            emit(f'Join714P{len(plan)}',deps,pending)
            pending.clear()
            deps.clear()
    def walk(branch,box,chunk=None):
        nonlocal pos
        code=raw[pos];pos+=1
        i=pos
        own=chunk is None and sizes[i]<=args.size
        name=f'Sub714N{i}'
        if own:
            who=min(range(args.parts),key=costs.__getitem__)
            costs[who]+=sizes[i]
            chunk=(set(),[]) if not args.join and who==args.part else False
        if code>=100:
            hi,lo=children(box,code-100)
            a,ma=walk(branch,hi,chunk)
            b,mb=walk(branch,lo,chunk)
            if chunk is None and args.join:
                name=f'Join714P{len(plan)}'
                deps.update({ma,mb}-{name})
                chunk=(deps,pending)
            body=f'Region.join {code-100} (box{a} bal) (box{b} bal) (by decide +kernel)'
        elif chunk:
            geo,route,mask=ends[i]
            if geo>=0:
                chunk[0].add(f'Geometry.M714Leaf{geo}')
                body=f'Region.of_closed (fun x hx => geo{branch}_{i} hx)'
            elif code in (7,8,9):
                n={7:0,8:2,9:1}[code]
                body=f'Region.usePair {n} {mask} (by decide +kernel)'
            elif code==16:
                body=f'Region.useDown {mask} (by decide +kernel)'
            elif code>=10:
                a,b,m=((0,0,-1),(0,1,0),(0,1,-1),(1,0,0),(2,1,0),(2,1,-1))[code-10]
                body=f'Region.useAxis {a} {b} ({m}) {mask} (by decide +kernel)'
            elif route=='fx':
                body='Region.fx (by decide +kernel)'
            elif route=='radial' and code==6:
                body='Region.of_closed (strong_closed bal (by decide +kernel))'
            else:
                body=f'Region.byCode bal {code} (by decide +kernel)'
        if chunk:
            l,u=map(list,zip(*box))
            big,top=str(branch>=2).lower(),str(bool(branch%2)).lower()
            chunk[1].append(f'theorem box{i} (bal : M711) : Region {big} {top} !{l} !{u} := {body}\n')
            if own:emit(name,*chunk)
            if len(pending)>=96:flush()
        return i,name
    root=[walk(b,box) for b,box in enumerate(roots())]
    if args.join:
        flush()
        calls=' '.join(f'(box{i} bal)' for i,_ in root)
        emit('Final714',{mod for _,mod in root},[
            f'theorem verified (bal : M711) : M714 := Region.finish bal {calls}\n',
            '#print axioms Sphere.M714Work.Generated.verified\n'])
    key='join' if args.join else str(args.part)
    (out/f'plan714-{key}.json').write_text(json.dumps(plan),encoding='utf8')
    print(f'M714 {key}: {len(plan)} modules; work {costs}')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--map',type=Path,required=True)
    cli.add_argument('--inputs',type=Path,required=True)
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--size',type=int,default=1152)
    cli.add_argument('--part',type=int,default=0)
    cli.add_argument('--parts',type=int,default=18)
    cli.add_argument('--join',action='store_true')
    args=cli.parse_args()
    if not 0<=args.part<args.parts or args.size<9:cli.error('invalid partition')
    generate(args)

