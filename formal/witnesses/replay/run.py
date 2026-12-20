"""Prove the exported arithmetic comparisons. This does not prove interval enclosures."""
from prepare import here, cone, sizes, counts
from pathlib import Path as P
import sys,os,json,subprocess as sp,re,hashlib
from concurrent.futures import ThreadPoolExecutor
sys.path[:0]=[str(here.parents[1]),str(cone)]
from accept import audit,validate_source
from batch import emit

def expr(op,args):
    a=list(map(int,args))
    if op=='kink':
        r,w,c,d,*v=a
        assert len(v)==36 and r in (0,1)
        return f'kink {str(bool(r)).lower()} ({w}) ({c}) ({d}) ['+','.join(
          f'({i},{j},{k})' for i,j,k in zip(v[::3],v[1::3],v[2::3]))+']'
    assert op in ('strict','lower','chord','tail','eitherSide','cut')
    return op+' '+' '.join(f'({i})' for i in a)

def join(xs):
    while len(xs)>1:
        xs=['('+' && '.join(xs[i:i+2])+')' for i in range(0,len(xs),2)]
    return xs[0]

def facts(xs):
    for i in range(0,len(xs),32):
        yield f'theorem test{i} : {join(xs[i:i+32])} = true := by decide +kernel\n'

def prove(item):
    name,body,names=item
    text='import ReplayCore\nopen Sphere.Numerics\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\nnamespace '+name+'\n'+body+'\nend '+name+'\n'
    validate_source(text,name)
    assert names
    names=[name+'.'+s for s in names]
    text+=''.join('#print axioms '+s+'\n' for s in names)
    src=P(name+'.lean')
    src.write_text(text)
    dest=P('out')/(name+'.olean')
    p=sp.run(['lean','-j2','-o',str(dest),str(src)],capture_output=True,text=True)
    if p.returncode:
        print((p.stdout+p.stderr)[:2500],flush=True)
        p.check_returncode()
    audit(p.stdout,names)
    src.rename(dest.with_suffix('.lean'))
    print(name,len(names),flush=True)
    return [name,len(names),hashlib.sha256(dest.read_bytes()).hexdigest()]

def jobs(task,idx,stats):
    prefix=f'Cert{task}B{idx}P'
    if task!='M733':
        xs=[]
        for line in P('rows').open():
            node,tag,op,*args=line.split()
            xs.append(expr(op,args))
            stats[op]=stats.get(op,0)+1
        size=512 if task=='M715' else 2048
        for i in range(0,len(xs),size):
            part=xs[i:i+size]
            yield prefix+str(i),''.join(facts(part)),['test'+str(j) for j in range(0,len(part),32)]
    else:
        b=json.loads((here/'blocks.json').read_text())[idx]
        for start in range(b['first'],b['last']+1,6):
            body,names=[],[]
            for leaf in range(start,min(start+6,b['last']+1)):
                src=P(str(leaf)+'.log')
                lines=src.read_text().splitlines()
                n=int(lines[0].split()[1])
                m=len(lines)-1-9*n
                assert m>=0
                ns='Leaf'+str(leaf)
                if m:
                    assert emit(src,'scratch')==m*n
                    body.append(P('scratch').read_text().split('\n',1)[1].replace('Sample733',ns))
                    names.extend(ns+'.sample'+str(j) for j in range(m))
                cuts=[expr('cut',l.split()) for l in P(str(leaf)+'.cuts').read_text().splitlines()]
                body.append('namespace '+ns+'\n'+''.join(facts(cuts))+'end '+ns+'\n')
                names.extend(ns+'.test'+str(j) for j in range(0,len(cuts),32))
                stats['rows']=stats.get('rows',0)+n*m
                stats['cuts']=stats.get('cuts',0)+len(cuts)
                stats['pairs']=stats.get('pairs',0)+m
            if names:yield prefix+str(start),''.join(body),names
        assert stats['rows']==b['rows']

if __name__=='__main__':
    task,number=sys.argv[1:]
    idx=int(number)
    P('out').mkdir()
    stats={}
    with ThreadPoolExecutor(2) as pool:
        result=list(pool.map(prove,jobs(task,idx,stats)))
    assert result
    P(number+'.json').write_text(json.dumps(dict(task=task,index=idx,stats=stats,modules=result)))
