"""Use only source or products of this execution. Run in formal/."""
import sys,os,json,tarfile
from pathlib import Path as P
sys.path.insert(0,str(P.cwd().parent/'scripts'))
import build_local as b, accept
from internal_build import restore,internal
os.chdir('..')
from verification_modes import tasks,boundary,conditional
os.chdir('formal')
from link470 import link
mode=sys.argv[1]
def pack(name,paths):
    with tarfile.open(name+'.tar.gz','w:gz',compresslevel=1) as t:
        for f in paths:
            if f.exists():t.add(f,arcname=f.relative_to(b.CACHE))

def compile_link(name,source):
    rel=P(name.replace('.','/'))
    path=rel.with_suffix('.lean')
    out=b.CACHE/rel.with_suffix('.olean')
    out.parent.mkdir(exist_ok=True,parents=True)
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_text(source)
    b.run_lean(['-o',str(out),str(path)],b.environment())

def audit(k):
    b.compile_modules(['SphereProofs.'+k])
    accept.run(P('SphereChecks/'+k+'.lean').read_text(),b.environment(),['Sphere.Proofs.verified'+k])

if mode=='part':
    i=int(sys.argv[2])
    ks=sorted(set(tasks)-boundary)
    lanes=[[] for _ in range(18)]
    loads=[0]*18
    def weight(k):return sum(p.stat().st_size for p in P('SphereWork',k).rglob('*.lean'))+P(tasks[k]['proof']).stat().st_size+30000
    for k,w in sorted(((k,weight(k)) for k in ks),key=lambda x:-x[1]):
        n=loads.index(min(loads))
        loads[n]+=w
        lanes[n].append('SphereProofs.'+k)
    b.compile_modules(lanes[i])
    pack('part-'+str(i),[b.CACHE/'SphereProofs',b.CACHE/'SphereWork'])
elif mode=='analysis':
    for i in range(18):
        with tarfile.open(f'part-{i}.tar.gz') as t:t.extractall(b.CACHE,filter='data')
    restore('roots')
    b.compile_modules(['SphereTasks.Composition','SphereWork.M593.SignatureCheck','SphereWork.M594.Bridge','SphereWork.M595.Bridge'])
    src=P('SphereChecks/Analytic.lean.in').read_text()
    assert src==conditional(accept.finish(accept.parse()[0],False))
    a=src.index('  m593 :')
    z=src.index('  m603 :')
    assert src[a:z].count(' : ')==3
    src=src[:a]+'  cells : ∀ i : Fin 30, Blueprint.CellSpec i\n  tail : Blueprint.TailSpec\n'+src[z:]
    u='(Blueprint.assemble Blueprint.root_spec (Blueprint.finite_of_cells cert.cells) cert.tail)'
    src=src.replace('cert.m593','Sphere.Work.M593.M593_fromUpstreamExact '+u).replace('cert.m594','Sphere.External.M594.m594_of_exactUpstream '+u).replace('cert.m595','fun a b => Sphere.Work.M595.Bridge.m595_of_upstream a b '+u)
    src='import Blueprint.RootBridge\nimport Blueprint.Cover\nimport SphereWork.M593.SignatureCheck\nimport SphereWork.M594.Bridge\nimport SphereWork.M595.Bridge\n'+link(src,compile_link,analytic=True)
    P('ColdAnalysis.lean').write_text(src)
    accept.run(src,b.environment(),['Sphere.Conditional.finalMain','Sphere.Conditional.finalFull'])
elif mode in ('seven','eight'):
    if mode=='eight':
        internal('audit')
        names=['ThomsonCompact.Statement.all_s_global_optimality']
        mod='ThomsonCompact.Main.Final'
        ks=['M593','M594','M595']
    else:
        restore('seven')
        names=['ThomsonN7.'+n for n in ('pentBipyramid_mem','thomson_seven','thomson_seven_unique')]
        mod='ThomsonN7.Solution'
        ks=['M637','M638']
    accept.run('import '+mod+'\n'+''.join('#print axioms '+n+'\n' for n in names),b.environment(),names)
    for k in ks:audit(k)
    pack('checked-'+mode,[b.CACHE/'SphereProofs',b.CACHE/'SphereWork'])
