"""Link verified artifacts without rebuilding certificate modules."""
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor
import hashlib, json, os, subprocess as sp, shutil, zipfile, tempfile, time
import ci_delivery as ci
from ci_delivery import build_local as b, accept
import seven, eight
cache=b.CACHE
cache.mkdir(exist_ok=True)
locks=json.loads(P('formal/four-lock.json').read_text())
def restore(k,which):
    ident,digest=locks[k][which]
    with tempfile.TemporaryDirectory() as t:
        z=P(t)/'artifact.zip'
        url=f'https://api.github.com/repos/Phat-137/spherical-configuration-ecology-I/actions/artifacts/{ident}/zip'
        sp.run(['curl','-fsSL','--retry','6','--retry-all-errors','-H','@-','-o',str(z),url],
               input=('Authorization: Bearer '+os.environ['GH_TOKEN']+'\n').encode(),check=True)
        with z.open('rb') as f:assert 'sha256:'+hashlib.file_digest(f,'sha256').hexdigest()==digest
        with zipfile.ZipFile(z) as arc,arc.open(which+'.tar.zst') as stream:
            with sp.Popen(['tar','--zstd','-xf','-','-C',str(cache),'--transform=s@^generated/@@;s@^[.]crowd-cache/@@;s@^out/@@;s@^core/@@','--wildcards','*.olean*'],stdin=sp.PIPE) as proc:
                shutil.copyfileobj(stream,proc.stdin,1024*1024)
                proc.stdin.close()
                assert proc.wait()==0
    print(k,which,'free GiB',shutil.disk_usage('.').free>>30)

import sys
from verification_modes import boundary, groups, conditional
mode=sys.argv[1] if len(sys.argv)>1 else 'full'
assert mode in ('full','analytic',*groups)
all_db=accept.parse()[0]
selected=set(all_db) if mode=='full' else set(all_db)-boundary if mode=='analytic' else set(groups[mode])
print(mode,len(selected),'tasks')

def regular():
    db={k:v for k,v in all_db.items() if k in selected}
    idx=ci.receipt_index()
    required=ci.sources([ci.proof(k) for k in db])
    missing={f for f in required if f.startswith(ci.PROOFS) and f not in idx}
    print('Uncached:',sorted(missing))
    light={'M146','M347','M632','M881','M882','M883'}
    for k in light:
        assert ci.digest(P(ci.proof(k)))==ci.load(P('registry/accepted.json'))[k]['digest']
    assert all(f.split('/')[2].split('.')[0] in (accept.BUILT|light|{'M593','M594','M595'}|{'M'+k for k in locks}) for f in missing)
    groups={}
    for f in required & idx.keys():
        name,entry=idx[f]
        groups.setdefault(name,{})[f]=entry
    def page(i):
        return json.loads(sp.check_output(['gh','api','repos/{owner}/{repo}/actions/artifacts?per_page=100&page='+str(i)]))
    first=page(1)
    with ThreadPoolExecutor(3) as p:
        pages=[first,*p.map(page,range(2,(first['total_count']+99)//100+1))]
    ids={art['name']:art['id'] for data in pages for art in data['artifacts'] if not art['expired']}
    def group(pair):
        name,entries=pair
        with tempfile.TemporaryDirectory() as tmp:
            for attempt in range(4):
                try:
                    if name in ids:
                        p=P(tmp)/'bundle.zip'
                        with p.open('wb') as out:
                            sp.run(['gh','api','repos/{owner}/{repo}/actions/artifacts/'+str(ids[name])+'/zip'],stdout=out,check=True)
                    else:p=ci.artifact(name,P(tmp))
                    if not p:raise RuntimeError(name)
                    with zipfile.ZipFile(p) as z:
                        for f,hashes in entries.items():
                            for ext in ['.olean','.sha256']:
                                rel=f[7:-5]+ext
                                dest=cache/rel
                                dest.parent.mkdir(exist_ok=True,parents=True)
                                with z.open(rel) as a,dest.open('wb') as out:shutil.copyfileobj(a,out)
                                assert ci.digest(dest)==hashes[ext]
                    return
                except Exception:
                    if attempt==3:raise
                    time.sleep(4)
    with ThreadPoolExecutor(5) as pool:
        for i,_ in enumerate(pool.map(group,groups.items())):
            if i%30==0:print('Reviewed archives',i+1,len(groups))
    b.REQUIRED.update(f[7:-5].replace('/','.') for f in required & idx.keys())
    if selected & {'M637','M638'}:seven.fetch()
    return db

def four(k):
    restore(k,'base')
    restore(k,'links-join')
    mod='SphereProofs.M'+k
    b.compile_modules([mod])
    accept.run(P('formal/SphereChecks/M'+k+'.lean').read_text(),b.environment(),['Sphere.Proofs.verifiedM'+k])
    print('Accepted',mod)

with ThreadPoolExecutor(2) as pool:
    job=pool.submit(regular)
    for n in ['714','712','733','715']:
        if 'M'+n in selected:four(n)
    db=job.result()
if mode in groups:
    for k in sorted(selected):
        if k[1:] in locks:continue  # four() already checked this gate
        b.compile_modules(['SphereProofs.'+k])
        accept.run(P('formal/SphereChecks/'+k+'.lean').read_text(),b.environment(),['Sphere.Proofs.verified'+k])
        print('Accepted',k)
    print('Verified numerical group',mode,sorted(selected))
    sys.exit(0)
b.compile_modules(['SphereTasks.Composition']+['SphereProofs.'+k for k in db])
src=accept.finish(all_db,False)
assert src==P('formal/SphereChecks/FinishFull.lean.in').read_text()
from link470 import link
def compile_link(name,source):
    rel=P(name.replace('.','/'))
    path=rel.with_suffix('.lean')
    out=cache/rel.with_suffix('.olean')
    out.parent.mkdir(exist_ok=True,parents=True)
    (b.HERE/path).parent.mkdir(exist_ok=True,parents=True)
    (b.HERE/path).write_text(source)
    print('Link',name)
    b.run_lean(['-o',str(out),str(path)],b.environment())
if mode=='analytic':
    src=conditional(src)
    assert src==P('formal/SphereChecks/Analytic.lean.in').read_text()
    src=link(src,compile_link,analytic=True)
    accept.run(src,b.environment(),['Sphere.Conditional.finalMain','Sphere.Conditional.finalFull'])
    print('Verified conditional results only')
    sys.exit(0)
src=link(src,compile_link)
accept.run(src,b.environment(),['Sphere.Delivered.finalMain','Sphere.Delivered.finalFull'])
print('Verified finalMain and finalFull')
