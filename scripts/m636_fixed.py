"""Precompute the full M636 path and leaf reasons. Python 3 + NumPy."""
import ast, math, re
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import numpy as np

root=Path(__file__).resolve().parents[1]/'formal/SphereWork/M636'
source=(root/'DistinctReplay.lean').read_text(encoding='utf8')
def tensor(name):
    text=source.split('def initial'+name+' : T8 := ')[1].split('\ndef ')[0].split('\n\n')[0]
    a=ast.literal_eval(text.replace('#v',''))
    assert np.shape(a)==(8,8,8) and max(abs(x) for r in a for s in r for x in s)<2**55
    return np.array(a,dtype=np.int64)

def halves(a,k):
    # The upward rounded average stays within the input range.
    v=np.moveaxis(a,k,0)
    l,r=[],[]
    for _ in range(8):
        l.append(v[0])
        r.append(v[-1])
        v=(v[:-1]+v[1:]+1)//2
    return [np.moveaxis(np.stack(w),0,k) for w in (l,r[::-1])]

@cache
def tangent(interval):
    l,h=interval
    m=(l+h)/2
    opt=math.isqrt((1<<90)//(2*(1-m)))
    t=[math.floor(Q(313416723,10**10)*opt*(1+(l+(h-l)*i/7-m)/(2*(1-m)))) for i in range(8)]
    assert max(map(abs,t))<2**55
    return np.array(t,dtype=np.int64)

def children(box,a,d,depth):
    k=depth%3
    l,h=box[k]
    m=(l+h)/2
    for interval,b,c in zip(((l,m),(m,h)),halves(a,k),halves(d,k)):
        yield box[:k]+(interval,)+box[k+1:],b,c,depth+1

initial=(((Q(-9,10),Q(41,50)),)*3,tensor('A'),tensor('D'),0)
def tree(box,a,d,depth):
    if box[1][1]<box[0][0] or box[2][1]<box[1][0]:return 's'
    if np.max(d)<0:return 'd'
    x,y,z=map(tangent,box)
    if np.all(a<=x[:,None,None]+y[None,:,None]+z):return 't'
    assert depth<48
    return 'b'+''.join(tree(*c) for c in children(box,a,d,depth))

def certificate(match):
    path=match[1]
    paths.append(path)
    state=initial
    for c in path:
        state=list(children(*state))[int(c)]
    tags=tree(*state)
    codes.append(tags)
    return f'm636_materialize "{path}" "{tags}"'

from collections import Counter
stats=Counter()
paths=[]
for p in sorted(root.glob('Replay*.lean')):
    s=p.read_text(encoding='utf8')
    codes=[]
    out=re.sub(r'^m636_materialize "([01]*)"(?: "[bsdt]+")?',certificate,s,flags=re.M)
    if codes:
        freq=Counter(''.join(codes))
        assert freq['b']+len(codes)==sum(freq.values())-freq['b']
        stats.update(freq)
        p.write_bytes(out.encode())
paths.sort()
assert all(not b.startswith(a) for a,b in zip(paths,paths[1:]))
assert sum(Q(1,2**len(path)) for path in paths)==1
print(len(paths),'disjoint roots cover the cube',stats)
