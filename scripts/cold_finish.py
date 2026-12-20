"""Link only modules compiled by one successful cold run."""
import os,sys,json,subprocess as sp,tarfile,tempfile,shutil
from pathlib import Path as P
from ci_delivery import build_local as b,accept
from link470 import link
from verification_modes import boundary,direct,upstream,tasks
run=os.environ['COLD_RUN']
assert run.isdigit()
def gh(*args):
    return sp.check_output(['gh',*args])
meta=json.loads(gh('api',f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}"))
assert meta['path']=='.github/workflows/cold.yml' and meta['conclusion']=='success' and meta['head_branch']=='main'
sp.run(['git','diff','--exit-code',meta['head_sha'],'HEAD','--','formal'],check=True,stdout=sp.DEVNULL)
cache=b.CACHE
cache.mkdir(exist_ok=True)
import zipfile
ids={}
for page in range(1,30):
    row=json.loads(gh('api',f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}/artifacts?per_page=100&page={page}"))
    for a in row['artifacts']:
        if not a['expired']:ids[a['name']]=a['id']
    if page*100>=row['total_count']:break
def fetch(name):
    with tempfile.TemporaryDirectory() as tmp:
        url=f"https://api.github.com/repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ids[name]}/zip"
        z=P(tmp)/'package.zip'
        sp.run(['curl','-fsSL','--retry','6','--retry-all-errors','-H','@-','-o',str(z),url],input=('Authorization: Bearer '+os.environ['GH_TOKEN']+'\n').encode(),check=True)
        with zipfile.ZipFile(z) as arc:arc.extractall(tmp)
        z.unlink()
        files=list(P(tmp).iterdir())
        assert len(files)==1,files
        f=files[0]
        if name.startswith('base-') or name in ['result-'+k for k in direct]:
            sp.run(['tar','--zstd','-xf',str(f),'-C',str(cache),'--transform=s@^generated/@@;s@^[.]crowd-cache/@@;s@^out/@@;s@^core/@@','--wildcards','*.olean*'],check=True)
        elif f.name.endswith('.zst'):
            sp.run(['tar','--zstd','-xf',str(f),'-C',str(b.HERE)],check=True)
        else:
            with tarfile.open(f) as t:t.extractall(cache,filter='data')
        print(name,shutil.disk_usage('.').free>>30,'GiB free',flush=True)
for i in range(18):fetch(f'part-{i}')
for n,count in enumerate((8,18,18,18,11,5,1)):
    for i in range(count):fetch(f'wave-{n}-{i}')
for name in ('seven','checked-seven','checked-eight'):fetch(name)
for item in json.loads(P('scripts/cold-matrix.json').read_text())['regular']:
    if item['i']==0:
        fetch('result-'+item['task'] if item['n']>1 else 'proof-'+item['task']+'-0')
for k in sorted(direct):
    fetch('base-'+k)
    fetch('result-'+k)
for k in tasks.keys()-direct:
    assert (cache/'SphereProofs'/(k+'.olean')).exists(),k
b.compile_modules(['SphereTasks.Composition']+['SphereProofs.'+k for k in sorted(direct)])
def compile_link(name,s):
    rel=P(name.replace('.','/'))
    out=cache/rel.with_suffix('.olean')
    src=rel.with_suffix('.lean')
    out.parent.mkdir(parents=True,exist_ok=True)
    (b.HERE/src).parent.mkdir(parents=True,exist_ok=True)
    (b.HERE/src).write_text(s)
    b.run_lean(['-o',str(out),str(src)],b.environment())
src=accept.finish(accept.parse()[0],False)
assert src==P('formal/SphereChecks/FinishFull.lean.in').read_text()
accept.run(link(src,compile_link),b.environment(),['Sphere.Delivered.finalMain','Sphere.Delivered.finalFull'])
print('Verified finalMain and finalFull from run',run)
