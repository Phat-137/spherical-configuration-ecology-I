"""Extract M733 packet metadata without ever evaluating its dot product.

Run from formal/ with the original input-{task}-{shard} .tgz and the
corresponding verified CertM733B*P*.olean on LEAN_PATH. --conditional
imports no arithmetic archive and takes the original checks as hypotheses.
"""
from fractions import Fraction as F
from pathlib import Path
import tarfile,json,sys,argparse
from tempfile import TemporaryDirectory
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'witnesses/compact733'))
from batch import emit

def rat(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'

def triple(a):
    return '⟨'+','.join(map(rat,a))+'⟩'

def unpack(src):
    lines=src.splitlines()
    _,n=lines[0].split()
    n=int(n)
    rows=[[F(float(t)) for t in l.split()] for l in lines[1:9*n+1]]
    scale=max(t.denominator for r in rows for t in r)
    for r in rows:assert len(r)==9
    cols=[]
    for i in range(9):
        vals,err=[],[]
        for r in rows[i::9]:
            c,e,*g=[int(t*scale) for t in r]
            vals.extend([c,*g])
            err.append(e)
        cols.append(f'⟨Array.mk {vals},Array.mk {err}⟩')
    samples=[]
    for row in lines[9*n+1:]:
        l=[F(float(t)) for t in row.split()]
        a,b,c,d,e,g,x,y,z,L=l
        v=[a*d,a*e+b*d,b*e,a*g+c*d,b*g+c*e,c*g,x,y,z]
        D=max(t.denominator for t in v+[L])
        u=[int(t*D) for t in v]
        bias=sum(map(abs,u))*(1<<128)
        threshold=int(L*D)*scale
        data=f'⟨{triple(l[:3])},{triple(l[3:6])},{triple(l[6:9])},{rat(L)},{D},{u},{bias},{max(0,threshold)},{max(0,-threshold)}⟩'
        samples.append((data,u))
    return n,scale,cols,samples

def bridge(src,shard,leaf,start,conditional=False,limit=None,standalone=False):
    n,s,cols,samples=unpack(src)
    if not samples:return
    mod=f'CertM733B{shard}P{start+6*((leaf-start)//6)}'
    old=mod+'.Leaf'+str(leaf)
    ns=f'Sphere.M733Proof.Mid.Archive.Leaf{leaf}'
    # Reuse the original printer for the two groups of nine constants.
    # This only materializes columns, and never evaluates plus/minus.
    with TemporaryDirectory() as d:
        p=Path(d)/'leaf.log'
        q=Path(d)/'batch'
        p.write_text(src)
        emit(p,q)
        defs,proofs=q.read_text().split('theorem sample0',1)
        proofs=('theorem sample0'+proofs).splitlines()
        pp,mm=[defs.split('def '+name+' ',1)[1].split(':= ',1)[1].split('\ndef ',1)[0] for name in ['plus','minus']]
    args='a b c d e f g h i'
    body=['import SphereWork.M733.ArchiveBound','import SphereWork.M733.ArchiveFast']
    if standalone:
        body+=[defs.split("namespace Sample733")[1].replace("set_option maxHeartbeats 0","namespace "+old+"\nset_option maxHeartbeats 0"),*proofs[:-1],"end "+old]
    elif conditional:
        old=ns+'.Source'
        body+=[defs.split('namespace Sample733',1)[1].replace('set_option maxHeartbeats 0','namespace '+old+'\nset_option maxHeartbeats 0'),'end '+old]
    else:
        body+=['import '+mod]
    body+=['namespace '+ns, 'set_option maxHeartbeats 0','set_option maxRecDepth 16384',
           f'def table : Table := ⟨{n},{s},['+',\n  '.join(cols)+']⟩']
    for label,fn,expr in [('ps','plus',pp),('ms','minus',mm)]:
        nums=[row.strip().split(' * ')[0] for row in expr.split(' +\n')]
        assert len(nums)==9
        body+=[f'def {label} : List ℕ := ['+',\n  '.join(nums)+']',
            f'theorem shape{label} ({args} : ℕ) : {old}.{fn} {args} = packed {label} [{args.replace(" ",",")}] := by rfl']
    body+=['theorem linked : Linked (8*table.n) table.cols ps ms := by',
           '  repeat\' (refine fastLink (by decide +kernel) ?_)','  exact Linked.nil',
           f'theorem frame : Frame table ps ms {old}.lanes {old}.rowMask :=',
           '  ⟨linked, by decide +kernel, by decide +kernel, by decide +kernel⟩']
    for i,(data,u) in enumerate(samples[:limit]):
        pos=' '.join(str(max(0,t)) for t in u)
        neg=' '.join(str(max(0,-t)) for t in u)
        h=''
        proof=old+f'.sample{i}'
        if conditional:
            expr=proofs[i].split(' : ',1)[1].split(' := ',1)[0]
            for symbol in ['plus','minus','lanes','rowMask']:
                expr=expr.replace(symbol,old+'.'+symbol)
            h=f'(original : {expr}) '
            proof='original'
        body+=[f'def sample{i}Data : Sample := {data}',
            f'theorem sample{i}Bound {h}: Bound table sample{i}Data :=',
            f'  transfer (z:=sample{i}Data) frame (by decide +kernel) (by decide +kernel)',
            f'    (Archive.bind (z:=sample{i}Data) (shapeps {pos}) (shapems {neg}) (by decide +kernel) (by decide +kernel) {proof})']
    body+=['#print axioms sample0Bound','end '+ns,'']
    return '\n'.join(body)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('shard',type=int)
    cli.add_argument('out',type=Path)
    cli.add_argument('--leaf',type=int)
    cli.add_argument('--conditional',action='store_true')
    cli.add_argument('--limit',type=int)
    args=cli.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    plan=json.loads((root/'witnesses/replay/blocks.json').read_text())[args.shard]
    with tarfile.open(args.input) as f:
        for j in range(plan['first'],plan['last']+1):
            if args.leaf is not None and args.leaf!=j:continue
            txt=bridge(f.extractfile(f'./{j}.log').read().decode(),args.shard,j,plan['first'],args.conditional,args.limit)
            if txt:(args.out/f'Archive733Leaf{j}.lean').write_text(txt,encoding='utf8')
