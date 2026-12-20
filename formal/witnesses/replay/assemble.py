"""Run from formal/. Restore arithmetic modules once and build only new links."""
from pathlib import Path as P
import shutil, os, json, subprocess as sp, sys, zipfile, hashlib, re
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
sys.path.insert(0,str(P.cwd()))
import build_local as build
from accept import run
task, mode=sys.argv[1:3]
num=task[1:]
repo=P('SphereWork')/task
prep=P('prep'+num)
generated=P('generated')
manifest=P('witnesses/replay')/(task+'.archives.json')
config=json.loads(manifest.read_text())
if task=='M733':
    config.update(parts=83,name='Sphere.M733Proof.Mid.finished733',type='M202 → M401 → M201 → M733')
parts=config['parts']
def call(*args,**kw):
    sp.run(args,check=True,**kw)
def fetch(name):
    i,digest=config['archives'][name]
    with TemporaryDirectory() as tmp:
        arch=P(tmp)/'old.zip'
        call('curl','-sSfL','--retry','6','--retry-all-errors','-H','@-',
             f'https://api.github.com/repos/{os.environ["GITHUB_REPOSITORY"]}/actions/artifacts/{i}/zip','-o',arch,input=('Authorization: Bearer '+os.environ['GH_TOKEN']+'\n').encode())
        if 'sha256:'+hashlib.file_digest(arch.open('rb'),'sha256').hexdigest()!=digest:
            raise ValueError('archive mismatch: '+name)
        kind=name.split('-')[0]
        with zipfile.ZipFile(arch) as z:
            if kind=='arithmetic':
                z.extract('verified.tar.zst',tmp)
                call('tar','--zstd','-xf',P(tmp)/'verified.tar.zst','--wildcards','out/*.olean*')
            elif kind=='geometry':
                for f in z.namelist():
                    if '.olean' in f:z.extract(f,'Geometry')
            else:
                z.extractall(dict(input='inputs',report='reports',core='core',addresses='.')[kind])
def env():
    e=build.environment()
    e.pop('GH_TOKEN',None)
    e['LEAN_PATH']=os.pathsep.join([str(p.resolve()) for p in (generated,P('out'))]+[e['LEAN_PATH'],str(P.cwd())])
    return e
def fresh():
    build.compile_modules(['SphereTasks.Batch733'],env())
    call('lean','-o','.crowd-cache/ReplayCore.olean','witnesses/replay/ReplayCore.lean',env=env())
    if task=='M715':
        call(sys.executable,'-B','witnesses/replay/prepare.py',task)
        P('inputs').mkdir()
        for i in range(54):
            call('tar','-czf',f'inputs/{i}.tgz','-C',f'parts/{i}','./rows')
        call(sys.executable,'-B','witnesses/replay/recover.py',task)
        call('zstd','-q',task+'.jsonl')
        call(sys.executable,'-B',repo/'offline.py','--out',prep)
        mods=[*config['imports'],'SphereWork.M715.BasicBool']
        files=['inputs',task+'.jsonl.zst']
    else:
        call(sys.executable,'-B',repo/'adaptive.py','--out',prep,'--forest')
        mods=[*config['imports'],'SphereWork.M733.ArchiveBasis','SphereWork.M733.MatrixFast']
        files=[]
    build.compile_modules(mods,env())
    call('tar','--zstd','-cf','base.tar.zst',prep,'.crowd-cache',*files)

def adaptive_plan(k):
    if k=='join':
        shutil.copyfile(prep/'Final733.lean',generated/'Final733.lean')
        return ['Final733']
    lo=int(k)*16+1
    hi=min(lo+15,1322)
    ids=range(lo,hi+1)
    call(sys.executable,'-B',repo/'adaptive.py','--out',generated,'--leaf',*map(str,ids))
    m=f'Forest733x{lo}to{hi}'
    shutil.copyfile(prep/(m+'.lean'),generated/(m+'.lean'))
    return [f'Archive733Leaf{i}' for i in ids]+[m]

def setup():
    if task in ("M715","M733"):return fresh()
    if os.environ.get('COLD_REPLAY')=='1':
        call('tar','--zstd','-xf','raw.tar.zst')
        P(task+'.jsonl').unlink()
        for i in [*range(config['old']),*['g'+str(n) for n in range(4)]]:
            call('tar','--zstd','-xf',f'piece-{i}.tar.zst')
    else:
        with ThreadPoolExecutor(6) as pool:list(pool.map(fetch,config['archives']))
    os.environ.pop('GH_TOKEN',None)
    for i in range(config['old']):
        rec=json.loads(P(f'reports/{i}.json').read_text())
        assert rec['task']==task and rec['index']==i and rec['modules']
        for mod,_,sha in rec['modules']:
            assert hashlib.sha256(P(f'out/{mod}.olean').read_bytes()).hexdigest()==sha,mod
    call('zstd','-dk',task+'.jsonl.zst')
    call(sys.executable,'-B',repo/'offline.py','--out',prep)
    if task=='M712':
        import tarfile
        def rows(file):
            with tarfile.open(file) as tar:return tar.extractfile('./rows').read().splitlines()
        for i in range(config['old']):
            if rows(prep/f'{i}.tgz')!=rows(P(f'inputs/{i}.tgz')):
                raise ValueError(f'Changed C++ inputs in shard {i}')
        for f in prep.iterdir():
            if f.suffix not in {'.bits','.tgz'}: f.unlink()
    build.CACHE.mkdir(exist_ok=True)
    shutil.copyfile('core/ReplayCore.olean',build.CACHE/'ReplayCore.olean')
    build.compile_modules(['SphereTasks.Batch733',*config['imports']],env())
    call('tar','--zstd','-cf','base.tar.zst','core','out','inputs',task+'.jsonl.zst',prep,'.crowd-cache',
         *(['Geometry'] if P('Geometry').exists() else []))
def compile_batch(k):
    if not (os.environ.get('COLD_REPLAY')=='1' and P('.base-ready').exists()):
        call('tar','--zstd','-xf','base.tar.zst')
        P('.base-ready').touch()
    generated.mkdir(exist_ok=True)
    if k=='join':
        for i in range(parts):call('tar','--zstd','-xf',f'links-{i}.tar.zst')
    if task=="M733":plan=adaptive_plan(k)
    else:
        args=['--join'] if k=='join' else ['--part',k,'--parts',str(parts)]
        call(sys.executable,'-B',repo/'batches.py','--map',task+'.jsonl.zst','--inputs',prep,'--out',generated,*args)
        plan=json.loads((generated/f'plan{num}-{k}.json').read_text())
    assert plan and len(set(plan))==len(plan)
    e=env()
    for i,m in enumerate(plan):
        assert re.fullmatch(r'[A-Za-z0-9_]+',m)
        print(k,i+1,'/',len(plan),m,flush=True)
        call('lean','-j4','-o',m+'.olean',m+'.lean',cwd=generated,env=e)
        (generated/(m+'.lean')).unlink()
    if k=='join':
        assert plan[-1]=='Final'+num
        name=config['name']
        run('import Final'+num+'\nopen Sphere.Tasks\nexample : '+config['type']+' := '+name+
            '\n#print axioms '+name+'\n',e,[name])
    call('tar','--zstd','-cf',f'links-{k}.tar.zst','generated')
if __name__=='__main__':
    if not __debug__:sys.exit('Python assertions required')
    if mode=='prepare':setup()
    else:compile_batch(mode)
