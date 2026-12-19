"""Resolve named inputs across all artifact pages of the immutable source run."""
import os, json, subprocess as sp, sys, zipfile, io, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from prepare import sizes

repo=os.environ['GITHUB_REPOSITORY']
run='50511373488'
base=f'repos/{repo}/actions'
def get(q):
    for i in range(6):
        p=sp.run(['gh','api',base+'/'+q],stdout=sp.PIPE)
        if p.returncode==0:return p.stdout
        time.sleep(2**i)
    raise RuntimeError(q)
def fetch(task,ids):
    assert json.loads(get('runs/'+run))['head_sha'].startswith('d19c136')
    byname={}
    for page in range(1,10):
        chunk=json.loads(get(f'runs/{run}/artifacts?per_page=100&page={page}'))['artifacts']
        for a in chunk:
            if not a['expired']: byname[a['name']]=a['id']
        if len(chunk)<100:break
    Path('inputs').mkdir(exist_ok=True)
    def one(i):
        key=f'input-{task}-{i}'
        art=byname.get(key)
        if not art:
            choices=json.loads(get(f'runs/{run}/artifacts?name={key}'))['artifacts']
            art=next(a['id'] for a in choices if a['name']==key and not a['expired'])
        with zipfile.ZipFile(io.BytesIO(get(f'artifacts/{art}/zip'))) as z:
            assert z.namelist()==[f'{i}.tgz'],z.namelist()
            z.extract(f'{i}.tgz','inputs')
    with ThreadPoolExecutor(4) as pool:list(pool.map(one,ids))
if __name__=='__main__':
    k=sys.argv[1]
    fetch(k,[int(sys.argv[2])] if len(sys.argv)>2 else range(sizes[k]))
