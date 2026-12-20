"""Compile only new geometric exclusions. Omitted leaves are logged separately."""
import sys, json, subprocess as sp, itertools, collections
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from build_local import environment,compile_modules
from accept import audit
task=sys.argv[1]
ns,mods={'M712':('Sphere.M712Bridge',['Angles']),
         'M714':('Sphere.M714Work',['BasicBool','EdgeBool']),
         'M715':('Sphere.M715',['BasicBool'])}[task]
mods=['SphereWork.'+task+'.'+m for m in mods]
sys.path.insert(0,str(Path('SphereWork')/task))
if task!='M712':from basic_bool import check
if task=='M714':from edge_bool import check4
def statement(b,i,c,box):
    n=f'geo{b}_{i}'
    l,u=map(list,zip(*box))
    if task=='M712':
        if c!=1:return
        B='!'+str(list(zip(l,u)))
        return n,f'theorem {n} {{a b m h k d : ℝ}} {{p : Fin 6 → ℝ}} (hc : chart p a b m h k d) (hm : contains {B} p) : False := outside hc hm (by decide +kernel)'
    large=b>=2 if task=='M714' else b==1
    if check(l,u,c,large):fn='check'
    elif task=='M714' and check4(l,u,c,large):fn='check4'
    else:return
    big=str(large).lower()
    proof=f'{fn}_sound (l := !{l}) (u := !{u}) (code := {c}) (large := {big}) (by decide +kernel)'
    if task=='M714':
        return n,f'theorem {n} {{x : Params}} (hx : x ∈ domain !{l} !{u}) : Good {"capsB" if large else "capsA"} x := {proof} hx'
    return n,f'''theorem {n} {{x : Params}} (hx : ∀ j : Fin 6, (((!{l} : Fin 6 → Int) j) : ℝ) ≤ 68719476736 * x j ∧ 68719476736 * x j ≤ (((!{u} : Fin 6 → Int) j) : ℝ)) : ¬ viable {big} x := {proof} hx'''
def rows():
    with open(task+'.jsonl') as f:
        for line in f:
            b,i,c,box,*_=json.loads(line)
            v=statement(b,i,c,box)
            counts[b,c,bool(v)]+=1
            if v:yield v
def build(k,batch):
    stem=out/f'{task}Leaf{k}'
    names=[ns+'.'+n for n,_ in batch]
    src=stem.with_suffix('.lean')
    src.write_text('\n'.join(['import '+m for m in mods]+['namespace '+ns,'set_option maxHeartbeats 1600000']+[s for _,s in batch]+['#print axioms '+n for n in names]+['end '+ns,'']),encoding='utf8')
    p=sp.run(['lean','-j2','-o',str(stem.with_suffix('.olean')),str(src)],env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    if p.returncode:print(p.stdout[:1800]);p.check_returncode()
    audit(p.stdout,names)
    stem.with_suffix('.ok').write_text('\n'.join(names))
    print(stem,len(names),flush=True)
out=Path('Geometry');out.mkdir(exist_ok=True)
env=environment()
counts=collections.Counter()
if sys.argv[-1]=='test':
    v=statement(0,1,1,[[2**40,2**40]]*5+[[0,0]] if task=='M712' else [[0,0],[0,0],[1,1],[1,1],[1,1],[0,0]] if task=='M714' else [[0,0]]*6)
    assert v
    build(0,[v])
else:
    compile_modules(mods,force=False)
    part,total=map(int,sys.argv[2:4]) if len(sys.argv)==4 else (0,1)
    for k,batch in enumerate(itertools.batched(rows(),256)):
        if k%total==part:build(k,batch)
    print(counts)
    (out/'coverage.json').write_text(json.dumps([[*k,v] for k,v in sorted(counts.items())]))
