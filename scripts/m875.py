"""M875 verification, run from formal/ on Linux."""
import os, sys, resource, time, json
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from witnesses.replay import cold
import accept

os.environ['SPHERE_JOBS']='1'
task, mode=sys.argv[1:]
work=Path('SphereWork')/task
prefix='SphereWork.'+task+'.'
cache=Path('.crowd-cache')/work
def unpack(name):
    cold.call('tar','--zstd','-xf',name+'.tar.zst')

def build(names):
    cold.b.compile_modules([prefix+m for m in names])

def bench(label,fn):
    t=time.monotonic()
    fn()
    seconds=round(time.monotonic()-t,2)
    rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024
    print(label,seconds,'s, largest child RSS so far',rss,'MiB',flush=True)
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as out:
        print(f'{label} · {seconds} s · peak child RSS {rss:.1f} MiB (cumulative)\n',file=out)
    return seconds


assert task=='M875'
groups=[[f'D{d}Eq{i}'] for d in (5,6) for i in (0,5,9,13,17,20)]
groups += [['D5W'],['D6W'],['D5S0'],['D6S0']]
groups += [[f'D{d}S{i}' for i in (2,3,4)] for d in (5,6)]
unpack('common')
if mode=='base':
    cold.call('tar','--zstd','-xf','group-integer.tar.zst','--wildcards','.crowd-cache/SphereWork/M875/IntegerStep.*')
    cold.b.REQUIRED.update(prefix+m for m in ('Core','D6Data','D6Accs','IntegerStep'))
    build(['D5Chain','D6Chain'])
    cold.call('tar','--zstd','-cf','common.tar.zst','.crowd-cache')
    sys.exit(0)
before=set(cache.iterdir())
cold.b.REQUIRED.update(prefix+p.stem for p in before if p.suffix=='.olean')
if mode=='join':
    for i, modules in enumerate(groups):
        unpack(f'group-{i}')
        cold.b.REQUIRED.update(prefix+m for m in modules)
    cold.regular(task,'0',1)
    sys.exit(0)
batch=groups[int(mode)]
bench(' '.join(batch),lambda:build(batch))
added=sorted(set(cache.iterdir())-before)
assert all(cache/(m+'.olean') in added for m in batch)
cold.call('tar','--zstd','-cf',f'group-{mode}.tar.zst',*map(str,added))
