"""Two isolated certificate tests, run from formal/ on Linux."""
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

if mode=='base':
    build(['Core'] if task=='M813' else ['D6Accs','D6Data'])
    cold.call('tar','--zstd','-cf','common.tar.zst','.crowd-cache')
    sys.exit(0)

unpack('common')
before=set(cache.iterdir())
cold.b.REQUIRED.update(prefix+p.stem for p in before if p.suffix=='.olean')
if task=='M813':
    names=[f'S{i:03d}' for i in range(144)]
    if mode=='join':
        for i in range(18):
            unpack(f'group-{i}')
        cold.b.REQUIRED.update(prefix+m for m in names)
        cold.regular('M813','0',1)
        sys.exit(0)
    i=int(mode)
    assert 0<=i<18
    batch=names[i::18]
    bench('M813 '+mode,lambda:build(batch))
else:
    assert task=='M875' and mode in ('baseline','integer')
    if mode=='baseline':
        # Exact copy of 8a62f8a:formal/SphereWork/M875/D6S1.lean in this isolated checkout.
        (work/'D6S1.lean').write_bytes(b'import SphereWork.M875.Core\nimport SphereWork.M875.D6Data\nimport SphereWork.M875.D6Accs\n\nnamespace Sphere.Work.M875\n\nlemma cert6_d6s1_ok : sumStepF d6a1 (certChunk1 cert6) d6a2 = true := by decide +kernel\n\nend Sphere.Work.M875\n')
    else:
        bench('IntegerStep soundness',lambda:build(['IntegerStep']))
    batch=['D6S1']
    bench('D6S1 '+mode,lambda:build(batch))
    accept.run("""import SphereWork.M875.D6S1
open Sphere.Work.M875
example : sumStepF d6a1 (certChunk1 cert6) d6a2 = true := cert6_d6s1_ok
#print axioms Sphere.Work.M875.cert6_d6s1_ok
""",cold.b.environment(),['Sphere.Work.M875.cert6_d6s1_ok'])
added=sorted(set(cache.iterdir())-before)
assert all(cache/(m+'.olean') in added for m in batch)
cold.call('tar','--zstd','-cf',f'group-{mode}.tar.zst',*map(str,added))
