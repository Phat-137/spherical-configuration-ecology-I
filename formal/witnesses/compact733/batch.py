"""Emit a kernel benchmark for the signed affine rows of one cone.py Q log."""
from fractions import Fraction as F
from pathlib import Path as P
import sys
def emit(src,dst):
 lines=P(src).read_text().splitlines()
 tag,size=lines[0].split()
 n=int(size)
 if tag!='Q' or n<=0 or len(lines)<=9*n+1: raise ValueError('Expected a nonempty Q log')
 rows=[[F(float(x)) for x in l.split()] for l in lines[1:9*n+1]]
 if any(len(r)!=9 for r in rows): raise ValueError("Expected centre, error and seven derivatives")
 scale=max(x.denominator for row in rows for x in row)
 B=1<<256;G=1<<240;O=1<<128
 mask=sum(B**(8*i) for i in range(n))
 tile=sum(B**i for i in range(8));allm=mask*tile
 def pack(row,s):
  a,b,*g=[int(x*scale) for x in row]
  v=[s*a-b]+[s*x for x in g]
  if max(map(abs,v))>=O: raise OverflowError("column")
  return sum((O+x)*B**j for j,x in enumerate(v))
 def num(i):
  if i.bit_length()<=4096:return hex(i)
  q=((i.bit_length()+4095)//4096//2)*4096
  return '('+num(i>>q)+' <<< '+str(q)+' ||| '+num(i%(1<<q))+')'
 def col(s,j):return num(sum(pack(rows[9*k+j],s)*B**(8*k) for k in range(n)))
 names='abcdefghi'
 def dot(s):return ' +\n  '.join(col(s,j)+' * '+x for j,x in enumerate(names))
 with P(dst).open('w') as f:
  print(f"""import SphereTasks.Batch733
namespace Sample733
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def plus ({' '.join(names)} : Nat) : Nat := {dot(1)}
def minus ({' '.join(names)} : Nat) : Nat := {dot(-1)}
def rowMask : Nat := {num(mask)}
def lanes : Nat := {num(allm)}
""",file=f)
  for i,l in enumerate(lines[1+9*n:]):
   a,b,c,d,e,g,*p,L=map(lambda x:F(float(x)),l.split())
   if len(p)!=3: raise ValueError("Expected three velocity components")
   v=[a*d,a*e+b*d,b*e,a*g+c*d,b*g+c*e,c*g]+p
   base=max(x.denominator for x in v+[L]);u=[int(x*base) for x in v]
   mass=sum(map(abs,u))*O;cut=int(L*base)*scale
   if mass>=G or abs(cut)>=G: raise OverflowError("weight or threshold")
   pos=' '.join(str(max(0,x)) for x in u);neg=' '.join(str(max(0,-x)) for x in u)
   print(f'theorem sample{i} : Sphere.M733.Batch.check (plus {pos} + minus {neg}) {mass} {max(0,cut)} {max(0,-cut)} lanes rowMask = true := by decide +kernel',file=f)
  print('end Sample733',file=f)
 return (i+1)*n
if __name__=='__main__':print(emit(*sys.argv[1:]))
