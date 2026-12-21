"""Generate a gap-free M813 cover with exact directed rounding at scale 2^28.
Run from any directory. No witness search is needed during Lean builds.
"""
from pathlib import Path as P
from math import isqrt
from itertools import pairwise
root=P(__file__).resolve().parents[1]/'formal/SphereWork/M813'
S=2**28
class I:
 def __init__(s,l,h=None):s.l=l;s.h=h if h!=None else l
 def __add__(s,b):return I(s.l+b.l,s.h+b.h)
 def __neg__(s):return I(-s.h,-s.l)
 def __sub__(s,b):return s+-b
 def __mul__(s,b):
  p=[x*y for x in (s.l,s.h) for y in (b.l,b.h)]
  return I(min(p)//S,-(-max(p)//S))
 def sq(s):return I(0 if s.l<=0<=s.h else min(s.l*s.l,s.h*s.h)//S,-(-max(s.l*s.l,s.h*s.h)//S))
 def inv(s):return I(S*S//s.h,-(-S*S//s.l))
 def root(s):return I(isqrt(max(0,s.l)*S),isqrt(s.h*S)+1 if s.h>0 else 0)
one=I(S);two=I(2*S);half=I(S//2)
g,h,j=[I(k*S).root() for k in (3,7,14)]
six=I(6*S).inv();three=I(3*S).inv()
def shells(l,r):
 t=I(l,r);inv=(one+t.sq()).inv();c=(one-t.sq())*inv;s=two*t*inv
 rows=[];points=[]
 for a,b in [(-c,-s),((c+g*s)*half,(s-g*c)*half),((c-g*s)*half,(s+g*c)*half)]:
  x=(a*j-one)*six;y=b*h*three;z=one-x.sq()-y.sq()
  if z.l<0:return
  points.append((x,y,z.root()));rows.extend([(x,2),(two*(x.sq()+y.sq())-one,1)])
 for i,k in [(1,0),(2,0),(2,1)]:
  x,y,z=points[i];u,v,w=points[k];a=x*u+y*v;b=z*w
  rows.extend([(a+b,2),(a-b,2)])
 return rows
cut=-9*S//10
ref=[(x.h,-w) for x,w in shells(0,0)]
mx=max(x for x,w in ref)
def ok(l,r):
 d=shells(l,r)
 if not d or d[-1][0].l<ref[-1][0] or min(x.l for x,w in d[:-1])<cut:return False
 p=[(x.l,w) for x,w in d]+ref
 a=b=c=0
 u=mx
 for v,w in sorted(p+[(cut,0)],reverse=True):
  if v<cut:v=cut
  if v<u:
   if min((a*v+b)*v+c,(a*u+b)*u+c)<0 or (a>0 and 2*a*v<-b<2*a*u and 4*a*c<b*b):return False
   u=v
  a+=w;b-=2*w*v;c+=w*v*v
 return True

# Grow each closed interval as far as the fixed predicate permits.
bounds=[5368709]
end=154981283
while bounds[-1]<end:
 lo=bounds[-1]
 a=lo
 b=min(end,lo+2048)
 while b<end and ok(lo,b):
  a,b=b,min(end,lo+2*(b-lo))
 if ok(lo,b):a=b
 else:
  while b-a>1:
   m=(a+b)//2
   if ok(lo,m):a=m
   else:b=m
 assert a>lo and ok(lo,a)
 bounds.append(a)

def tree(i,j):
 if j==i+1:return '.leaf'
 m=(i+j)//2
 return f'(.split {bounds[m]} {tree(i,m)} {tree(m,j)})'

n=144
cuts=[i*(len(bounds)-1)//n for i in range(n+1)]
def goal(i,j):
 return f'''{{v : ℝ}} (hv : ({bounds[i]} : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ ({bounds[j]} : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u)'''
imports=[]
for k,(i,j) in enumerate(pairwise(cuts)):
 name=f'S{k:03d}'
 imports.append('import SphereWork.M813.'+name)
 (root/(name+'.lean')).write_bytes(f'''import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_{name} : MTree := {tree(i,j)}

private theorem ok_{name} : checkMTree witness_{name} {bounds[i]} {bounds[j]} = true := by
  decide +kernel

theorem sound_{name} {goal(i,j)} :=
  checkMTree_sound ok_{name} hv

end Sphere.Work.M813
'''.encode())

nodes=[]
def join(i,j):
 if j==i+1:return f'sound_S{i:03d}'
 mid=(i+j)//2
 left,right=join(i,mid),join(mid,j)
 name=f'node_{len(nodes)}'
 nodes.append(f'''private lemma {name} {goal(cuts[i],cuts[j])} := by
  rcases le_or_gt ((S_val : ℝ) * v) ({bounds[cuts[mid]]} : ℝ) with hle | hgt
  · exact {left} ⟨hv.1, hle⟩
  · exact {right} ⟨hgt.le, hv.2⟩
''')
 return name
top=join(0,n)
p=root/'Tree.lean'
tail='private lemma t0_le'+p.read_text(encoding='utf8').split('private lemma t0_le')[1]
import re
tail=re.sub(r'node_\d+',top,tail)
p.write_bytes(('\n'.join(imports)+'\n\nnamespace Sphere.Work.M813\n\n'+'\n'.join(nodes)+'\n'+tail).encode())
print(len(bounds)-1,'leaves in',n,'shards')
