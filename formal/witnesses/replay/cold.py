"""Cold replay of the fixed witness trees. Run from formal/."""
import sys,os,subprocess as sp,json,tarfile,hashlib
from pathlib import Path as P
sys.path.insert(0,str(P.cwd()))
import build_local as b
from accept import run

def call(*args):
    sp.run(args,check=True)

def export(k):
    call('python3','-B','witnesses/replay/prepare.py',k)
    P('inputs').mkdir()
    for p in P('parts').iterdir():
        call('tar','-czf','inputs/'+p.name+'.tgz','-C',p,'./rows')
    call('python3','-B','witnesses/replay/recover.py',k)
    call('zstd','-q',k+'.jsonl')
    P('core/SphereTasks').mkdir(parents=True)
    os.environ['LEAN_PATH']=str(P('core').resolve())
    for m in ['SphereTasks/Batch733','ReplayCore']:
        call('lean','-o','core/'+m+'.olean',('witnesses/replay/' if m=='ReplayCore' else '')+m+'.lean')
    call('tar','--zstd','-cf','raw.tar.zst','inputs','core',k+'.jsonl',k+'.jsonl.zst')

def shard(k,i):
    call('tar','--zstd','-xf','raw.tar.zst')
    if i.startswith('g'):
        call('python3','-B','witnesses/replay/geometric.py',k,i[1:],'4')
        files=['Geometry']
    else:
        call('tar','-xzf','inputs/'+i+'.tgz')
        os.environ['LEAN_PATH']=str(P('core').resolve())
        call('python3','-B','witnesses/replay/run.py',k,i)
        P('reports').mkdir()
        P(i+'.json').rename('reports/'+i+'.json')
        files=['reports','out']
    call('tar','--zstd','-cf','piece-'+i+'.tar.zst',*files)

def gate(k):
    name='SphereProofs.'+k
    b.compile_modules([name])
    run(P('SphereChecks',k+'.lean').read_text(),b.environment(),['Sphere.Proofs.verified'+k])
    print('Passed',k)

SHARED = {'M412':['Reduction','Mono2'], 'M636':['ReplaySeed','Complete'],
          'M813':['Core'], 'M875':['D5Chain','D6Chain']}

def groups(k):
    if k=='M412':
        return [[f'Bridge{i}'] for i in range(4,17)]
    if k in ('M636','M813'):
        stem='ReplayGroup' if k=='M636' else 'S'
        return [[f'{stem}{j:03}' for j in range(i,144,18)] for i in range(18)]
    assert k=='M875'
    return ([[f'D{d}Eq{i}'] for d in (5,6) for i in (0,5,9,13,17,20)]
            + [['D5W'],['D6W'],['D5S0'],['D6S0']]
            + [[f'D{d}S{i}' for i in (2,3,4)] for d in (5,6)])

def shared(k):
    os.environ['SPHERE_JOBS']='1'
    b.compile_modules(['SphereWork.'+k+'.'+m for m in SHARED[k]])
    call('tar','--zstd','-cf','shared.tar.zst','.crowd-cache/SphereWork/'+k)

def regular(k,idx,total):
    if k in SHARED:
        os.environ['SPHERE_JOBS']='1'
        assert len(groups(k))==total
        call('tar','--zstd','-xf','shared.tar.zst')
        P('shared.tar.zst').unlink()
        folder=P('.crowd-cache/SphereWork')/k
        before=set(folder.iterdir())
        prefix='SphereWork.'+k+'.'
        b.REQUIRED.update(prefix+p.stem for p in before if p.suffix=='.olean')
        if idx!='join':
            names=groups(k)[int(idx)]
            b.compile_modules([prefix+m for m in names])
            added=sorted(set(folder.iterdir())-before)
            assert all(folder/(m+'.olean') in added for m in names)
            call('tar','--zstd','-cf',f'sub-{idx}.tar.zst',*map(str,added))
            return
        b.REQUIRED.update(prefix+m for batch in groups(k) for m in batch)
    if idx=='join':
        for i in range(total):call('tar','--zstd','-xf',f'sub-{i}.tar.zst')
    elif total>1:
        # Select independent branches at the widest dependency level.
        import re,graphlib
        graph={}
        def visit(m):
            if m in graph:return
            p=P(m.replace('.','/')+'.lean')
            graph[m]=re.findall(r'(?m)^import (SphereWork\.\w+[\w.]*)',p.read_text(encoding='utf-8-sig'))
            for dep in graph[m]:visit(dep)
        visit('SphereProofs.'+k)
        order=graphlib.TopologicalSorter(graph)
        order.prepare()
        layers=[]
        while order.is_active():
            level=sorted(order.get_ready())
            layers.append(level)
            order.done(*level)
        level=max(layers,key=len)
        assert len(level)>=total
        b.compile_modules(level[int(idx)::total])
        call('tar','--zstd','-cf',f'sub-{idx}.tar.zst','.crowd-cache/SphereWork/'+k)
        return
    gate(k)
    call('tar','--zstd','-cf',k+'.tar.zst','.crowd-cache/SphereProofs',*(['.crowd-cache/SphereWork'] if P('.crowd-cache/SphereWork').exists() else []))

if __name__=='__main__':
    mode,k,*args=sys.argv[1:]
    if mode=='shared':shared(k)
    elif mode=='export':export(k)
    elif mode=='shard':shard(k,*args)
    elif mode=='regular':regular(k,args[0],int(args[1]))
    elif mode=='gate':
        # Join has already extracted generated modules and project dependencies.
        e=b.environment()
        os.environ['LEAN_PATH']=os.pathsep.join(str(P(p).resolve()) for p in ['generated','out'])
        e['LEAN_PATH']=os.environ['LEAN_PATH']+os.pathsep+e['LEAN_PATH']+os.pathsep+str(P.cwd())
        b.compile_modules(['SphereProofs.'+k],e)
        run(P('SphereChecks',k+'.lean').read_text(),e,['Sphere.Proofs.verified'+k])
    elif mode=='lane':
        lanes=json.loads(P('witnesses/replay/lanes.json').read_text())
        jobs=lanes[int(k)]['batches']
        import tempfile, shutil
        for task in sorted({x for x,i in jobs}):
            with tempfile.TemporaryDirectory(dir=P.cwd().parent) as tmp:
                # Each task gets a separate cache and generated directory.
                home=P(tmp)/'formal'
                home.mkdir()
                for p in P.cwd().iterdir():
                    if p.name not in ('.crowd-cache','generated','inputs','core','out','Geometry'):
                        (home/p.name).symlink_to(p.resolve(),target_is_directory=p.is_dir())
                # build_local resolves its own location, so copy the entry module.
                (home/'build_local.py').unlink()
                shutil.copyfile('build_local.py',home/'build_local.py')
                sp.run(['gh','run','download',os.environ['GITHUB_RUN_ID'],'-R',os.environ['GITHUB_REPOSITORY'],'-n','base-'+task,'-D',str(home)],check=True)
                for x,i in jobs:
                    if x!=task:continue
                    print('Starting',task,i,flush=True)
                    sp.run(['python3','-Bu','witnesses/replay/assemble.py',task,str(i)],cwd=home,check=True)
                    (home/f'links-{i}.tar.zst').rename(f'{task}-links-{i}.tar.zst')
                    shutil.rmtree(home/'generated')
    else:raise ValueError(mode)
