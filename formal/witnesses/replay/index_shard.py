"""Index an existing input artifact without evaluating a witness or rebuilding it."""
from pathlib import Path
import argparse, json, tarfile
from itertools import islice
from hashlib import sha256

def projection(name, n, index):
    # run.join pairs adjacent terms and promotes an odd singleton unchanged.
    assert 0 <= index < n <= 32
    steps = []
    while n > 1:
        if index % 2:
            steps.append("right")
        elif index+1 < n:
            steps.append("left")
        n, index = (n+1)//2, index//2
    if not steps:
        return name
    proof = "by "
    for k,step in enumerate(reversed(steps)):
        proof += f"have hShard{k} := Sphere.Shard.{step} ({name}); "
        name = f"hShard{k}"
    return proof + "exact " + name

def groups(lines):
    it = iter(lines)
    while group := list(islice(it,32)):
        yield group

def index(task, shard, archive, manifest):
    module_counts = {}
    prefix = f'Cert{task}B{shard}P'
    def tests(stream, size, leaf=None, module=None):
        for batch, rows in enumerate(groups(stream)):
            start = batch*32
            mod = module or prefix+str(start//size*size)
            ns = mod if leaf is None else mod+f'.Leaf{leaf}'
            name = ns+'.test'+str(start%size)
            module_counts[mod] = module_counts.get(mod,0)+1
            for i,row in enumerate(rows):
                if leaf is None:
                    node,code,op,*args=row.split()
                else:
                    node,code,op,args=leaf,None,'cut',row.split()
                yield dict(node=int(node),code=int(code) if code else None,op=op,
                    args=list(map(int,args)),module=mod,proof=projection(name,len(rows),i))
    with tarfile.open(archive,'r:gz') as tar:
        if task!='M733':
            with tar.extractfile('./rows') as stream:
                yield from tests((l.decode() for l in stream),512 if task=='M715' else 2048)
        else:
            plan=json.loads(Path(__file__).with_name('blocks.json').read_text())[shard]
            first=plan['first']
            for leaf in range(first,plan['last']+1):
                mod=prefix+str(first+6*((leaf-first)//6))
                with tar.extractfile(f'./{leaf}.cuts') as stream:
                    yield from tests((l.decode() for l in stream),1<<30,leaf,mod)
                with tar.extractfile(f'./{leaf}.log') as stream:
                    tag,n=next(stream).split()
                    assert tag==b'Q'
                    data=sha256()
                    for _ in range(9*int(n)):
                        data.update(next(stream))
                    for j,l in enumerate(stream):
                        module_counts[mod]=module_counts.get(mod,0)+1
                        yield dict(node=leaf,op='sample',module=mod,proof=f'{mod}.Leaf{leaf}.sample{j}',
                                   coefficients=data.hexdigest(),velocity=l.decode().split())
    assert manifest['task']==task and manifest['index']==shard
    assert module_counts=={m:n for m,n,_ in manifest['modules']}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('report',type=Path)
    cli.add_argument('archive',type=Path)
    args=cli.parse_args()
    report=json.loads(args.report.read_text())
    for item in index(report['task'],report['index'],args.archive,report):
        print(json.dumps(item,separators=(',',':')))
