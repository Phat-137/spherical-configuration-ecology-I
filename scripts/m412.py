"""Run from formal/ with a fresh cache. One Lean process per runner."""
import os, sys, subprocess
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from witnesses.replay import cold

os.environ['SPHERE_JOBS']='1'
mode=sys.argv[1]
work=Path('SphereWork/M412')
prefix='SphereWork.M412.'
cache=Path('.crowd-cache')/work
shared=['Mono2','Reduction']
def unpack(name):
    subprocess.run(['tar','--zstd','-xf',name+'.tar.zst'],check=True)

if mode=='base':
    cold.b.compile_modules([prefix+m for m in shared])
    cold.call('tar','--zstd','-cf','common.tar.zst','.crowd-cache')
elif mode=='join':
    unpack('common')
    for i in range(4,17):
        unpack(f'bridge-{i}')
    cold.b.REQUIRED.update(prefix+p.stem for p in work.glob('*.lean'))
    cold.regular('M412','0',1)
else:
    i=int(mode)
    assert i in range(4,17)
    unpack('common')
    before=set(cache.iterdir())
    cold.b.REQUIRED.update(prefix+p.stem for p in before if p.suffix=='.olean')
    cold.b.compile_modules([prefix+f'Bridge{i}'])
    added=sorted(set(cache.iterdir())-before)
    assert cache/f'Bridge{i}.olean' in added
    cold.call('tar','--zstd','-cf',f'bridge-{i}.tar.zst',*map(str,added))
