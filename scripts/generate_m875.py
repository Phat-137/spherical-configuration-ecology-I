from pathlib import Path as P
import subprocess as sp, sys, re
import math
p=P('formal/SphereWork/M875')
sys.path.insert(0,str(P('formal').resolve()))
import build_local as b
env=b.environment()
b.compile_modules(['SphereWork.M875.D5Data','SphereWork.M875.D6Data'],env)
raw=sp.check_output(['lean','--stdin'],cwd='formal',env=env,input="import SphereWork.M875.D5Data\nimport SphereWork.M875.D6Data\nopen Sphere.Work.M875\n\ndef fqStr (x : FQ) := toString x.n ++ \"/\" ++ toString x.d1\ndef showRow (a : List KValF) := String.intercalate \" \" (a.map fun x => fqStr x.1 ++ \",\" ++ fqStr x.2)\ndef emit (c : CertDataF) : IO Unit := do\n  let a := (certChunk0 c).foldl vecAddKF (evalRowZeroF c.d)\n  IO.println (showRow a)\n  let mut b := a\n  for e in c.eq do\n    let row := eqRowKF c.d e.kind\n    IO.println (showRow [e.lam])\n    IO.println (showRow row)\n    b := vecAddKF b (row.map (KValF.mul e.lam.neg))\n    IO.println (showRow b)\n  for rows in [certChunk2 c,certChunk3 c,certChunk4 c] do\n    b := rows.foldl vecAddKF b\n    IO.println (showRow b)\n#eval emit cert5\n#eval emit cert6\n",encoding='utf8').splitlines()
def fq(x):return '⟨'+x.replace('/',', ')+'⟩'
def row(l):return '['+', '.join('('+', '.join(map(fq,x.split(',')))+')' for x in l.split())+']'
def denom(t):return math.lcm(*(int(d)+1 for d in re.findall(r'/(\d+)',t)))
def write(name,imports,s):
 text=''.join('import SphereWork.M875.'+i+'\n' for i in imports)+'\nnamespace Sphere.Work.M875\n\n'+s.strip()+'\n\nend Sphere.Work.M875\n'
 (p/(name+'.lean')).write_bytes(text.encode())
for d in [5,6]:
 k='D'+str(d)
 c='cert'+str(d)
 z='d'+str(d)
 lines=raw[73*(d-5):73*(d-4)]
 acc=[lines[0]]+lines[3:70:3]
 assert len(acc)==24
 if d==5:
  write('D5Accs',['D5Data'],'\n'.join('def d5a%d : List KValF := '%i+row(l) for i,l in enumerate([acc[0],acc[-1],lines[70],lines[71]],1)))
  for name in ['D6S0','D6S2','D6S3','D6S4','D6W','D6']:
   s=(p/(name+'.lean')).read_text(encoding='utf8')
   for x,y in [('D6','D5'),('cert6','cert5'),('d6','d5'),('evalRowZeroF 6','evalRowZeroF cert5.d'),('wDataCheckF 6 ','wDataCheckF 5 '),('constRowKF 6 ','constRowKF 5 '),('cCertificate 6 ','cCertificate 5 ')]:s=s.replace(x,y)
   assert not re.search(r'\b6\b|cert6|D6|d6',s),name
   (p/(name.replace('D6','D5')+'.lean')).write_bytes(s.encode())
 else:
  for i in [0,23]:
   t=(p/'D6Accs.lean').read_text(encoding='utf8').split('def d6a'+str(1+int(i>0))+' : List KValF := ')[1].splitlines()[0]
   assert t.replace(' ','')==row(acc[i]).replace(' ',''),i
 cuts=[0,5,9,13,17,20,23]
 def name(i):return z+('a1' if i==0 else 'a2' if i==23 else 'eq'+str(i))
 write(k+'Steps',[k+'Accs','Grouped'],'\n'.join('def '+name(i)+' : List KValF := '+row(acc[i]) for i in cuts[1:-1]))
 groups=[];parts=[];proofs=[];hyps=[]
 for i,j in zip(cuts,cuts[1:]):
  W=math.lcm(*(denom(lines[3*x+1]) for x in range(i,j)))
  D=math.lcm(*(denom(lines[3*x+2]) for x in range(i,j)))
  for l in [acc[i],acc[j]]:
   u=denom(l);D=math.lcm(D,u//math.gcd(u,W))
  a,b=name(i),name(j)
  part=f'(Grouped.part {c} {i} {j-i})'
  op=f'certChunk1 {part}'
  parts.append(op)
  g=k+'Eq'+str(i)
  groups.append(g)
  prop=f'sumStepF {a} ({op}) {b} = true'
  hyps.append(f'(h{i} : {prop})')
  proofs.append(f'Grouped.step {a} {b} {part} (by decide) (by decide) h{i}')
  write(g,[k+'Steps'],f'''private def scaleW : ℕ := {W}
private def scaleD : ℕ := {D}

private lemma checked : IntegerStep.check scaleW scaleD {a} {part} {b} = true := by
  decide +kernel

theorem ok{g} : {prop} :=
  IntegerStep.sound scaleW scaleD (by decide) (by decide) _ _ _ checked''')
 goal=f'sumStepF {z}a1 (certChunk1 {c}) {z}a2 = true'
 write(k+'Chain',[k+'Steps'],f'theorem chain{k}\n    '+'\n    '.join(hyps)+f' :\n    {goal} := by\n  apply Grouped.finish _ _ _ (by decide)\n  have hparts : certChunk1 {c} = '+' ++ '.join(parts)+' := by rfl\n  rw [hparts]\n  simp only [List.map_append, List.foldl_append]\n  rw ['+',\n      '.join(proofs)+']')
 write(k+'S1',[k+'Chain']+groups,f'lemma {c}_{z}s1_ok : {goal} :=\n  chain{k} '+' '.join('ok'+g for g in groups))
