from pathlib import Path
# Nonzero projections of each component's (L, D, W) forms.
# Every omitted projection is reduced to zero by the Lean proofs below.
names=['hh','hk','kk','hd','kd','dd','B','C','M']
mask=[
('67','7','0'),
('2568','68','245'),
('24568','',''),
('678','7','245'),
('01245678','0245678','012345'),
('7','',''),
('067','',''),
('24568','',''),
('678','7','245'),
('01245678','0245678','012345')]
weights=[4,2,2,4,4,1,1,2,4,4]
pre="""import SphereWork.M733.KeepCell

/- Exact sparse evaluation of the finite moments.
No approximation is added. The generic formulas and the thin ones are equal
as rational jets for arbitrary input, spans and moment indices. -/
namespace Sphere.M733Proof.Mid.MatrixFast
open QJet QForm Input
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem addZ (a : QJet) : a.add (QJet.fixed 0) = a := by
  simp [QJet.add,QJet.fixed]
theorem zAdd (a : QJet) : (QJet.fixed 0).add a = a := by
  simp [QJet.add,QJet.fixed]
theorem mulZ (a : QJet) : a.mul (QJet.fixed 0) = QJet.fixed 0 := by
  simp [QJet.mul,QJet.fixed,QJet.width,QJet.size]
theorem zScale (x : QJet) : x.scale 0 = QJet.fixed 0 := by
  simp [QJet.fixed,QJet.scale]
theorem mulScale (a : QJet) (b : ℚ) : (QJet.fixed b).mul a = a.scale b := by
  simp [QJet.mul,QJet.fixed,QJet.width,QJet.size,QJet.scale]

def meanProd (s : Span) (v : QJet) (k : ℕ) (q : QJet) : QJet :=
  if k ≤ 6 then (v.lowEven s.y k).mul q else
    let t := s.even (k+2)
    ⟨t.c*q.c, fun i => t.c*q.g i, t.r*q.width+|t.c| *q.r+|q.c| *t.r⟩

theorem meanProd_eq (s : Span) (v : QJet) (k : ℕ) (q : QJet) :
    meanProd s v k q = (s.mean v k).mul q := by
  unfold meanProd Span.mean
  split
  · rfl
  · simp [Span.even,QJet.interval,QJet.scale,QJet.mul,QJet.width,QJet.size]

def oddProd (s : Span) (k : ℕ) (q : QJet) : QJet :=
  ⟨0,fun _ => 0,(s.odd (k+2)).r * (q.width + |q.c|)⟩

theorem oddProd_eq (s : Span) (k : ℕ) (q : QJet) :
    oddProd s k q = (s.odd (k+2)).mul q := by
  simp [oddProd,Span.odd,QJet.interval,QJet.scale,QJet.mul,QJet.width,QJet.size]
  ring

variable (a : Input) (s : Fin 10 → Span) (k : ℕ)
"""
def added(xs):
    if not xs: return '(QJet.fixed 0)'
    res=xs[0]
    for v in xs[1:]: res=f'({res}.add {v})'
    return res
def generate():
    out=[pre]
    columns=[[] for _ in names]
    # Auxiliary formulas and basis projections used in each component.
    deps = [
        'alpha sig','tau gamma','eps vv tau gamma nil','sig',
        'eps uu vv alpha tau gamma rho','nil','alpha nil','eps vv tau gamma nil','sig',
        'eps uu vv alpha tau gamma rho']
    slots = ['67','2568','2568','678','0125678','67','067','2568','678','0125678']
    for i,((l,d,w),wt) in enumerate(zip(mask,weights)):
        coeffs=','.join('Input.'+x+('Form' if x=='nil' else 'R') for x in deps[i].split())
        bases=','.join('QForm.base'+names[int(j)] for j in slots[i])
        laws=['QForm.times','QForm.plus']
        if i not in [5,6]: laws.append('QForm.sq')
        laws.extend(['mulZ','addZ'])
        if i!=5: laws.append('zAdd')
        if i: laws.append('zScale')
        laws.append('mulScale')
        p=[]
        for j,x in enumerate(names):
            js=str(j)
            xs=[]
            if js in l: xs.append(f'(meanProd (s {i}) a.v{i} k a.l{i}.{x})')
            if js in d: xs.append(f'(oddProd (s {i}) k a.d{i}.{x})')
            if js in w: xs.append(f'(a.w{i}R.{x}.scale ((s {i}).small (k+2)))')
            r=added(xs)
            p.append(r)
            if xs: columns[j].append(f'((part{i} a s k).{x}.scale {wt})')
        tag=f'a.d{i} a.w{i}R' if d else 'nilForm nilForm'
        extra=f',Input.d{i},Input.w{i}R,oddProd_eq' if d else ''
        out+=[f'def part{i} : QForm :=\n  ⟨'+',\n   '.join(p)+'⟩',
              f'theorem part{i}_eq : (s {i}).term a.v{i} a.l{i} {tag} k = part{i} a s k := by',
              f'  simp only [Span.term,part{i},meanProd_eq,Input.l{i}{extra},',
              f'    {coeffs},',
              f'    {bases},',
              '    '+','.join(laws)+']\n']
    out+=['def row : QForm :=\n  ⟨'+',\n   '.join(added(col) for col in columns)+'⟩',
        'theorem row_eq : a.finiteRow s k = row a s k := by',
        '  simp only [Input.finiteRow,'+','.join(f'part{i}_eq' for i in range(10))+']',
        '  simp only [row,'+','.join(f'part{i}' for i in range(10))+',',
        '    QForm.times,QForm.plus,mulZ,addZ,zAdd,mulScale]',
        '#print axioms row_eq',
        'end Sphere.M733Proof.Mid.MatrixFast\n']
    return '\n'.join(out)


def groups(p, width=4):
    """Emit the same row witnesses, sharing reduction within a bounded group."""
    from matrix733 import forms
    if isinstance(width,int) and width < 1:
        raise ValueError('width must be positive')
    qs,_=forms(p)
    start=next(i for i,q in enumerate(qs) if "finiteRow" in q)
    if isinstance(width,int):
        bounds=[(i,min(i+width,hi)) for lo,hi in [(0,start),(start,len(qs))]
                for i in range(lo,hi,width)]
    else:
        if min(width)<1 or sum(width)!=len(qs)-start:
            raise ValueError('expected a positive partition of the finite rows')
        bounds=[(0,start)]
        for count in width:
            first=bounds[-1][1]
            bounds.append((first,first+count))
    for first,last in bounds:
        ids=range(first,last)
        terms=[f'table.matches {i} {qs[i]} = true' for i in ids]
        names=[f'hm{i}' for i in ids]
        tag=f'group{first}' if len(ids)>1 else names[0]
        yield f'  have {tag} : '+(' ∧\n      '.join(terms))+' := by'
        if first>=start:
            yield '    simp only [MatrixFast.row_eq]'
        yield '    decide +kernel'
        if len(ids)>1:
            yield '  obtain ⟨'+','.join(names)+f'⟩ := {tag}'

def rows(p, conditional=False, width=4):
    """Drop-in replacement for matrix733.rows, with an extra MatrixFast import."""
    from matrix733 import rows as original
    source=original(p,conditional=True)
    if conditional:
        return source
    out=[]
    for line in source.splitlines():
        if line.startswith('    (hm'):
            continue
        out.append(line)
        if line=='  intro x z pos':
            out.extend(groups(p,width))
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    Path(__file__).with_name('MatrixFast.lean').write_text(generate(),encoding='utf8')
