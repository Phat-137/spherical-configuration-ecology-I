"""Bind the original C++ parameters to the verified arithmetic packets."""
from fractions import Fraction as F
from pathlib import Path
import io,gzip,json,argparse,math,tarfile,tempfile,subprocess as sp
from forest733 import inp,vec,q
from archive733 import root
from archive_fast import bridge
from archive_routes import read_block,ledger_source,route_source
from params733 import collect,program

def tup(xs):
    return '⟨'+','.join(q(x) for x in xs)+'⟩'
def array(xs):
    return '!['+','.join(xs)+']'
def setup(r,p):
    from matrix733 import forms
    cutoff=2+sum("finiteRow" in row for row in forms(p)[0])
    spans=array(tup([0 if l<.0001 else l,max(h,.0001),y]) for l,h,y in zip(p[10:40:3],p[11:40:3],p[12:40:3]))
    charges=[]
    for i in range(5):
        j,u,t=p[45+3*i:48+3*i]
        rate=(F(p[26+3*i])+F(p[27+3*i]))/F(p[10])
        assert 0<=rate<1 and abs(float(rate)-t)<1e-14
        charges.append(tup([j,rate,u]))
    S=1<<32
    bl,bh,ml,mh=p[65:]
    bounds=[math.floor(bl*S)-1,math.ceil(bh*S)+1,math.floor(ml*S)-1,math.ceil(mh*S)+1]
    low=[]
    for sign in [1,-1]:
        for i in [4,5,None,6]:
            v=sign*float.fromhex(r[7][i])-float.fromhex(r[8][i]) if i else -.03
            m=math.floor(v*S)-1
            low.append(max(0,m) if i and r[9][i]==sign else m)
    signs=' '.join(f'({i})' for i in r[9][4:])
    return f"""def input : Input := {inp(r,p[:10])}
def plan : Plan := ⟨{cutoff},{spans},{array(charges)},{q(p[60])},{vec(p[40:45])}⟩
def frameBox : FrameBox := ⟨{','.join(map(str,bounds))},{vec(low)}⟩
theorem signs : frameBox.checks input {signs} = true := by decide +kernel
theorem reg : input.regular = true := by decide +kernel
theorem clip : input.clipAll plan.a = true := by decide +kernel
"""
def render(i,b,r,p,log,k,start,standalone=False):
    from matrix_fast import rows
    ns=f'Sphere.M733Proof.Mid.Archive.Leaf{i}'
    old=f'CertM733B{k}P{start+6*((i-start)//6)}.Leaf{i}'
    s='import SphereWork.M733.CompleteCell\nimport SphereWork.M733.MatrixFast\n'+bridge(log,k,i,start,standalone=standalone)
    s+=f'\nnamespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 32768\nset_option Elab.async false\n'
    s+=setup(r,p)+rows(p,width=11)+'\n'+ledger_source(b,"CutProof" if standalone else old,standalone=standalone)+'\n'+route_source(b)+'\n'
    signs=' '.join(f'({j})' for j in r[9][4:])
    s+=f"""theorem cert : input.VCert {signs} :=
  FrameBox.complete signs ledgerGood (quad frameBox.reject{' (by decide +kernel)'*(len(b.codes)//2)}) rows reg clip
end {ns}
namespace Sphere.M733Proof.Mid.Leaf{i}
theorem cert : {ns}.input.VCert {signs} := {ns}.cert
#print axioms cert
end Sphere.M733Proof.Mid.Leaf{i}
"""
    return s
def main(a):
    a.out.mkdir(exist_ok=True,parents=True)
    k=a.shard
    plan=json.loads((root/'witnesses/replay/blocks.json').read_text())[k]
    start=plan['first']
    assert start<=a.first<=a.last<=plan['last']
    with tempfile.TemporaryDirectory() as tmp:
        cpp=Path(tmp)/'plan.cpp';exe=Path(tmp)/'plan'
        cpp.write_text(program())
        sp.run(['clang++','-std=c++20','-ffp-contract=off','-O2','-UNDEBUG',str(cpp),'-o',str(exe)],check=True)
        params={i:(r,p) for i,r,p in collect(a.map,a.archive,exe) if a.first<=i<=a.last}
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(a.archive.read_bytes()))) as ar:
        for i,b in read_block(a.archive,a.hints,k):
            if a.first<=i<=a.last:
                r,p=params.pop(i)
                log=ar.extractfile(f'./{i}.log').read().decode()
                (a.out/f'Archive733Leaf{i}.lean').write_text(render(i,b,r,p,log,k,start),encoding='utf8')
    assert not params
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    for arg in ('archive','map','hints','out'):cli.add_argument('--'+arg,type=Path,required=True)
    for arg in ('shard','first','last'):cli.add_argument('--'+arg,type=int,required=True)
    main(cli.parse_args())
