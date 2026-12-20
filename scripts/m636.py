"""Isolated M636 replay. Share prerequisites, then join only stamped shards."""
import os, sys, re
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from witnesses.replay import cold

os.environ['SPHERE_JOBS']='1'
mode=sys.argv[1]
work=Path('SphereWork/M636')
prefix='SphereWork.M636.'
cache=Path('.crowd-cache')/work
names=[p.stem for p in sorted(work.glob('ReplayGroup*.lean'))]+['ReplaySeedLeaves']
assert len(names)==145
shards=[[] for _ in range(18)]
loads=[0]*len(shards)
def weight(module):
    tags=re.findall(r'^m636_materialize "[01]*" "([bsdt]+)"',
                    (work/(module+'.lean')).read_text(encoding='utf8'),re.M)
    assert tags
    return sum(len(t) for t in tags)
for w,m in sorted(((weight(m),m) for m in names),reverse=True):
    i=loads.index(min(loads))
    shards[i].append(m)
    loads[i]+=w

if mode=='base':
    cold.b.compile_modules([prefix+'ReplayMaterialize'])
    cold.call('tar','--zstd','-cf','common.tar.zst','.crowd-cache')
else:
    cold.call('tar','--zstd','-xf','common.tar.zst')
    before=set(cache.iterdir())
    cold.b.REQUIRED.update(prefix+p.stem for p in before if p.suffix=='.olean')
    if mode=='join':
        for i in range(len(shards)):
            cold.call('tar','--zstd','-xf',f'group-{i}.tar.zst')
        cold.b.REQUIRED.update(prefix+m for m in names)
        cold.regular('M636','0',1)
    else:
        i=int(mode)
        print('M636',i,loads[i],shards[i])
        cold.b.compile_modules([prefix+m for m in shards[i]])
        added=sorted(set(cache.iterdir())-before)
        assert all(cache/(m+'.olean') in added for m in shards[i])
        cold.call('tar','--zstd','-cf',f'group-{i}.tar.zst',*map(str,added))
