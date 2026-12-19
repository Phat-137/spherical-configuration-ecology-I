"""Extract the original M714 preorder choices. No parameter search."""
import argparse, hashlib, lzma, sys
from collections import Counter
from pathlib import Path
from basic_bool import check
from edge_bool import check4

ROOT=Path(__file__).resolve().parents[2]
SEVEN=ROOT/'witnesses/seven'

def tree():
    raw=lzma.decompress((SEVEN/'M714.tree.xz').read_bytes())
    if hashlib.sha256(raw).hexdigest()!=(SEVEN/'M714.txt').read_text().split()[2]:
        raise ValueError('M714 witness digest mismatch')
    return raw

def roots():
    s=2**25
    for big in [False,True]:
        spans=([(700,870),(70,280),(620,800),(0,280),(0,620)] if big else
               [(620,807),(0,300),(550,807),(0,460),(0,680)])
        for pair in [(0,(2*s+2)//3),(2*s//3,s)]:
            yield [(a*s//1000,(b*s+999)//1000) for a,b in spans]+[pair]

def children(box,axis):
    a,b=box[axis];mid=(a+b)//2
    if not a<mid<b:raise ValueError('degenerate split')
    return (box[:axis]+[child]+box[axis+1:] for child in [(mid,b),(a,mid)])

sys.path.insert(0,str(ROOT))
from SphereWork.M714 import project_bool as P
from SphereWork.M714.variation_bool import prepare,check as axis
from SphereWork.M714.pair_bool import pair_test

def select(l,u,c,big,top):
    selection=[]
    if c in (7,8,9):
        if pair_test(l,u,c,big,selection)=='pass':return 'pair',sum(1<<j for j in selection)
    elif c>=10:
        if axis(l,u,c,big,lower=not top,sharp=True,selection=selection):
            return 'down' if c==16 else 'axis',sum(1<<j for j in selection)
    elif c==5:
        if P.check_angle(l,u,c,big):return 'angle',0
    elif c==6:
        if P.check_six(l,u,c,big):return 'six',0
        ll,uu=P.refine_box(l,u,big)
        if any(a>b for a,b in zip(ll,uu)):return 'radial',0
        fx=prepare(l,u,big,True)[4]
        if fx.l>fx.u or fx.l>(14092862 if big else 10066330)*2048:return 'fx',0
    elif P.check_strong(l,u,c,big):return 'radial',0
    raise ValueError(f'failed code {c} in {l}..{u}')

def write(path):
    counts=Counter()
    raw=tree()
    pos=geo=0
    path.mkdir(exist_ok=True,parents=True)
    def visit(branch,box):
        nonlocal pos,geo
        c=raw[pos];pos+=1
        if 100<=c<106:
            for child in children(box,c-100):visit(branch,child)
            return
        if not 1<=c<=16:raise ValueError(f'bad leaf {pos}')
        l,u=zip(*box)
        old=check(l,u,c,branch>=2) or check4(l,u,c,branch>=2)
        if old:geo+=1
        if c==16 and branch%2:raise ValueError('descending pair in upper domain')
        route,mask=('geo',0) if old else select(l,u,c,branch>=2,branch%2)
        counts[c,route]+=1
        print(pos,branch,c,(geo-1)//256 if old else -1,route,mask,file=f)
    with (path/'routes714.txt').open('w') as f:
        for branch,box in enumerate(roots()):visit(branch,box)
    if pos!=len(raw) or geo!=4646:raise ValueError((pos,len(raw),geo))
    print(counts)
    print('M714',len(raw),'nodes,',geo,'previous geometric leaves')

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--out',type=Path,required=True)
    write(cli.parse_args().out)

