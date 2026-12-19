"""Restore M733 arithmetic once, bind the geometric leaves and join their proofs.

Run from formal/. Configured in witnesses/replay/M733.archives.json. No numerical
search or recompilation of the original arithmetic is performed by this script.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path as P
import re
import shutil
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import time
import zipfile

sys.path.insert(0,str(P.cwd()))
import build_local as build
from accept import audit

repo=P('SphereWork/M733')
gen=P('generated')
old=P('out')
cfg=json.loads(P('witnesses/replay/M733.archives.json').read_text())
blocks=json.loads(P('witnesses/replay/blocks.json').read_text())
tree=P('../论文全文/cert/mirror/regions/force.tree')
cone=P('M733-cone.xz')
addresses=P('M733.jsonl.zst')
hints=json.loads(P('witnesses/compact733/cone.json').read_text())
url='https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/m733-cone-v1/M733-cone.xz'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def matches(path,want):
    if digest(path)!=want:
        raise ValueError(f'Digest mismatch for {path}')


def command(*cmd,**kwargs):
    sp.run(cmd,check=True,**kwargs)


def write(path,data):
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')


def request(artifact,path,span=None):
    assert str(artifact).isdigit()
    addr=f'https://api.github.com/repos/{os.environ["GITHUB_REPOSITORY"]}/actions/artifacts/{artifact}/zip'
    opt=['--range',span] if span else []
    command('curl','-fsSL','--retry','7','--retry-all-errors','--connect-timeout','25',
            '-H','@-',*opt,addr,'-o',path,input=('Authorization: Bearer '+os.environ['GH_TOKEN']+'\n').encode())


def fetch(key):
    artifact,sha=cfg['archives'][key]
    with TemporaryDirectory() as folder:
        path=P(folder)/'source.zip'
        request(artifact,path)
        matches(path,sha.removeprefix('sha256:'))
        kind=key.split('-')[0]
        with zipfile.ZipFile(path) as z:
            if kind=='arithmetic':
                src=z.extract('verified.tar.zst',folder)
                command('tar','--zstd','-xf',src,'--wildcards','out/*.olean*')
            else:
                z.extractall({'input':'inputs','report':'reports','addresses':'.','core':'core'}[kind])


def env():
    e=build.environment()
    e.pop('GH_TOKEN',None)
    e['LEAN_PATH']=os.pathsep.join([str(gen.resolve()),str(old.resolve()),e['LEAN_PATH']])
    return e


def common():
    if P('shared733.tar.zst').is_file():
        os.environ.pop('GH_TOKEN',None)
        extract_base()
    else:
        fetch('core-M733')
        fetch('addresses-M733')
        os.environ.pop('GH_TOKEN',None)
        command('curl','-fsSL','--retry','7','--retry-all-errors',url,'-o',cone)
        assert cfg[cone.name]==hints['xz']
        matches(tree,hints['tree'])
        matches(cone,hints['xz'])
        matches(addresses,cfg[addresses.name])
        build.CACHE.mkdir(exist_ok=True)
        shutil.copyfile('core/ReplayCore.olean',build.CACHE/'ReplayCore.olean')
    build.compile_modules([*cfg['imports'],'SphereWork.M733.ArchiveBasis','SphereWork.M733.MatrixFast'],env())
    command('tar','--zstd','-cf','shared733.tar.zst','.crowd-cache',cone,addresses)


def bounds(k):
    step=cfg['leaves_per_job']
    # Even the first or last job of a shard cannot exceed a matrix of 256.
    assert 2<=step<=100
    b=blocks[k]
    return [(i,min(i+step-1,b['last'])) for i in range(b['first'],b['last']+1,step)]


def check_report(k):
    report=json.loads(P(f'reports/{k}.json').read_text())
    b=blocks[k]
    assert report['task']=='M733' and report['index']==k and report['stats']['rows']==b['rows']
    expected={f'CertM733B{k}P{i}' for i in range(b['first'],b['last']+1,6)}
    assert expected=={m for m,_,_ in report['modules']}
    for m,n,sha in report['modules']:
        assert n>0
        matches(old/(m+'.olean'),sha)


def stage(k):
    for kind in ('report','input','arithmetic'):
        fetch(f'{kind}-M733-{k}')
    os.environ.pop('GH_TOKEN',None)
    check_report(k)
    # One stored ZIP entry per shard. Inside it place the common .tgz first,
    # then independent zstd frames containing only six leaves of old results.
    payload=P(f'payload{k}.bin')
    source=P(f'inputs/{k}.tgz')
    b=blocks[k]
    offsets=[]
    with payload.open('wb') as stream:
        with source.open('rb') as f:shutil.copyfileobj(f,stream)
        stream.flush()  # subprocess tar writes directly to the shared descriptor
        for i in range(b['first'],b['last']+1,6):
            offsets.append(stream.tell())
            files=sorted(old.glob(f'CertM733B{k}P{i}.olean*'))
            assert files
            command('tar','--zstd','-cf','-',*files,stdout=stream)
        offsets.append(stream.tell())
    # Each member has an independent tar header. Record restore intervals as
    # separate archives, so no assumptions about concatenated tar readers.
    plan=[]
    with payload.open('rb') as stream:
        for lo,hi in bounds(k):
            start=(lo-b['first'])//6
            stop=(hi-b['first'])//6+1
            pos=offsets[start:stop+1]
            stream.seek(pos[0])
            sha=hashlib.sha256(stream.read(pos[-1]-pos[0])).hexdigest()
            plan.append(dict(first=lo,last=hi,pos=pos,sha=sha,
                        size=source.stat().st_size,input=digest(source)))
    write(P(f'index{k}.json'),dict(include=plan))
    print('stage',k,'old bytes',sum(p.stat().st_size for p in old.glob('*')),
          'packed',payload.stat().st_size,'ranges',len(plan))


def unpack(k,data,modules,m):
    assert len(data)==m['size'] and hashlib.sha256(data).hexdigest()==m['input']
    assert hashlib.sha256(modules).hexdigest()==m['sha']
    P('inputs').mkdir(exist_ok=True)
    P(f'inputs/{k}.tgz').write_bytes(data)
    pos=m['pos']
    for a,b in zip(pos,pos[1:]):
        command('tar','--zstd','-xf','-',input=modules[a-pos[0]:b-pos[0]])


def restore(k,m):
    artifact=os.environ['PAYLOAD_ID']
    with TemporaryDirectory() as folder:
        path=P(folder)/'source.zip'
        # GitHub serves a redirect to a range-capable object. Fall back to
        # the full shard if an intermediary ignores or rejects byte ranges.
        try:
            request(artifact,path,f'0-{m["size"]+4095}')
            with path.open('rb') as f:
                head=f.read(30)
                assert head[:4]==b'PK\x03\x04' and struct.unpack_from('<H',head,8)[0]==0
                off=30+sum(struct.unpack_from('<HH',head,26))
                f.seek(off)
                data=f.read(m['size'])
                assert hashlib.sha256(data).hexdigest()==m['input']
            start=off+m['pos'][0]
            end=off+m['pos'][-1]
            if path.stat().st_size<end:
                request(artifact,path,f'{start}-{end-1}')
            with path.open('rb') as f:
                if path.stat().st_size>=end:f.seek(start)
                modules=f.read(end-start)
                assert hashlib.sha256(modules).hexdigest()==m['sha']
        except (AssertionError,sp.CalledProcessError,struct.error):
            request(artifact,path)
            with zipfile.ZipFile(path) as z,z.open(f'payload{k}.bin') as f:
                data=f.read(m['size'])
                f.seek(m['pos'][0])
                modules=f.read(m['pos'][-1]-m['pos'][0])
        os.environ.pop('GH_TOKEN',None)
        unpack(k,data,modules,m)


def compile_one(name,e,declaration=None):
    assert re.fullmatch('[A-Za-z0-9_]+',name)
    src=gen/(name+'.lean')
    print('building',name,flush=True)
    start=time.monotonic()
    p=sp.run(['lean','-j4','-o',name+'.olean',src.name],cwd=gen,env=e,
             capture_output=True,text=True,errors='replace')
    if p.returncode:
        print((p.stdout+p.stderr)[:8000],flush=True)
        p.check_returncode()
    if declaration:audit(p.stdout,[declaration])
    print('checked',name,round(time.monotonic()-start,2),'seconds',
          (gen/(name+'.olean')).stat().st_size,'bytes',flush=True)
    src.unlink()


def extract_base():
    command('tar','--zstd','-xf','shared733.tar.zst')
    matches(tree,hints['tree'])
    matches(cone,hints['xz'])
    matches(addresses,cfg[addresses.name])
    gen.mkdir(exist_ok=True)


def worker(k):
    m=json.loads(os.environ['RANGE_JSON'])
    if isinstance(m['pos'],str):m['pos']=json.loads(m['pos'])
    lo,hi=m['first'],m['last']
    assert (lo,hi) in bounds(k)
    restore(k,m)
    extract_base()
    args=['--map',addresses,'--out',gen,'--first',str(lo),'--last',str(hi)]
    command(sys.executable,'-B',repo/'generate733.py','--archive',f'inputs/{k}.tgz',
            '--hints',cone,'--shard',str(k),*args)
    command(sys.executable,'-B',repo/'forest733.py',*args)
    e=env()
    for i in range(lo,hi+1):
        compile_one(f'Archive733Leaf{i}',e,f'Sphere.M733Proof.Mid.Leaf{i}.cert')
    names=json.loads((gen/f'forest733-{lo}-{hi}.json').read_text())
    assert names
    for name in names:compile_one(name,e)
    write(gen/f'sums{lo}.json',{f.name:digest(f) for f in gen.glob('*.olean*')})
    command('tar','--zstd','-cf',f'fresh-{k}-{lo}.tar.zst',gen)


def image(k):
    loaded=set()
    with P(f'payload{k}.bin').open('rb') as stream:
        idx=json.loads(P(f'index{k}.json').read_text())['include']
        assert [(r['first'],r['last']) for r in idx]==bounds(k)
        for m in idx:
            stream.seek(m['pos'][0])
            chunk=stream.read(m['pos'][-1]-m['pos'][0])
            assert hashlib.sha256(chunk).hexdigest()==m['sha']
            for a,b in zip(m['pos'],m['pos'][1:]):
                if a in loaded:continue
                loaded.add(a)
                command('tar','--zstd','-xf','-',input=chunk[a-m['pos'][0]:b-m['pos'][0]])
    for lo,hi in bounds(k):
        path=P(f'fresh-{k}-{lo}.tar.zst')
        command('tar','--zstd','-xf',path)
        path.unlink()
        sums=json.loads((gen/f'sums{lo}.json').read_text())
        for i in range(lo,hi+1):assert f'Archive733Leaf{i}.olean' in sums
        for f,sha in sums.items():matches(gen/f,sha)
    # All original and new proofs remain ordinary, unmodified Lean modules.
    # One read-only image per shard reduces disk usage during final import.
    name=f'proof733-{k}.sqfs'
    command('mksquashfs',old,gen,name,'-noappend','-no-progress','-comp','zstd',
            '-Xcompression-level','12','-b','131072','-processors','2')
    write(P(name+'.json'),dict(sha=digest(P(name)),bytes=P(name).stat().st_size,
          raw=sum(p.stat().st_size for folder in [old,gen] for p in folder.glob('*.olean*'))))


def finish():
    extract_base()
    old.mkdir(exist_ok=True)
    mounted=[]
    try:
        raw=packed=0
        for k,b in enumerate(blocks):
            image=P(f'proof733-{k}.sqfs')
            stat=json.loads(P(str(image)+'.json').read_text())
            matches(image,stat['sha'])
            raw+=stat['raw']
            packed+=stat['bytes']
            dest=P(f'shard733-{k}').resolve()
            dest.mkdir()
            command('sudo','mount','-t','squashfs','-o','ro,loop,nodev,nosuid',image,dest)
            mounted.append(dest)
            for module in dest.rglob('*.olean*'):
                (old/module.name).symlink_to(module)
            assert all((old/f'Archive733Leaf{i}.olean').is_file() for i in range(b['first'],b['last']+1))
        print('On disk:',packed,'bytes. Uncompressed:',raw,'bytes.',flush=True)
        command(sys.executable,'-B',repo/'forest733.py','--join','--cached',old,'--out',gen)
        script=gen/'Final733.lean'
        with script.open('a') as f:
            print('open Sphere.Tasks\nexample : M202 → M401 → M201 → M733 := Sphere.M733Proof.Mid.finished733',file=f)
        shutil.copyfile(script,'Final733.lean')
        compile_one('Final733',env(),'Sphere.M733Proof.Mid.finished733')
        print('Checked exact task and transitive axiom allowlist: Sphere.M733Proof.Mid.finished733')
        command('tar','--zstd','-cf','complete733.tar.zst','Final733.lean',gen)
    finally:
        for dest in reversed(mounted):sp.run(['sudo','umount',dest])


if __name__=='__main__':
    if not __debug__:sys.exit('Assertions required')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=['common','stage','worker','image','join'])
    cli.add_argument('index',type=int,nargs='?')
    args=cli.parse_args()
    assert len(blocks)==cfg['parts']==74
    if args.mode=='common':common()
    elif args.mode=='join':finish()
    else:
        assert 0<=args.index<len(blocks)
        {'stage':stage,'worker':worker,'image':image}[args.mode](args.index)
