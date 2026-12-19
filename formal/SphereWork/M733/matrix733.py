"""Emit Lean row witnesses for variation.hpp::good, in original array order.

The surrounding namespace supplies input : Input, plan : Plan, table : Table.
Conditional mode is for testing the assembly separately from table matching.
"""
def forms(p):
    if len(p)<65 or p[61] not in (0,3,4) or any(v not in (0,1) for v in p[62:64]):
        raise ValueError('bad M733 parameter layout')
    dest=int(p[61])
    def face(j,sign):
        d='Input.nilForm' if j==2 else f'input.d{j}'
        if sign<0:d=f'({d}.times (QJet.fixed (-1)))'
        return f'((input.line{j} plan).plus {d})'
    qs=['input.H1']
    at={}
    for j in range(5):
        loan=j in (1,2) and p[61+j]
        for k in ((-1,1) if loan else (0,)):
            for sign in ((1,) if j==2 else (1,-1)):
                at[j,sign,k]=len(qs)
                q=face(j,sign)
                qs.append(f'(assist {q} {face(dest,k)})' if loan else q)
    count=int(p[64])-len(qs)
    if count not in (7,11,15,18,20,21):
        raise ValueError("unsupported M733 moment cutoff")
    qs.extend(f'(input.finiteRow plan.a {k})' for k in range(count))
    if len(qs)!=p[64]:
        raise ValueError(f'M733 row count {len(qs)} != {p[64]}')
    return qs,at

def rows(p,conditional=False):
    qs,at=forms(p)
    count=sum("finiteRow" in row for row in qs)
    dest=int(p[61])
    def hit(j,s=1,k=0):
        term=f'r{at[j,1 if j==2 else s,k]}'
        return f'(by rw [nilNeg]; exact {term})' if j==2 and s==-1 else term
    def both(j):
        return f'⟨{hit(j)},{hit(j,-1)}⟩'
    out=['set_option maxHeartbeats 0 in','set_option maxRecDepth 16384 in','theorem rows']
    if conditional:
        out.extend(f'    (hm{i} : table.matches {i} {q} = true)' for i,q in enumerate(qs))
    out+=['    : table.System input plan := by','  intro x z pos',
          '  have nilNeg : Input.nilForm.times (QJet.fixed (-1)) = Input.nilForm := by',
          '    simp [Input.nilForm,QForm.times,QJet.mul,QJet.width,QJet.size,QJet.fixed]']
    for i,q in enumerate(qs):
        proof=f'hm{i}' if conditional else 'by decide +kernel'
        out.append(f'  have r{i} := pos {q} ⟨{i},by decide +kernel,{proof}⟩')
    out+=['  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,',
          f'    {both(0)}, {both(3)}, {both(4)}, ?_, r0, ?_⟩',
          '  · unfold Plan.paid; decide +kernel']
    for j in range(5):
        out+=['  · unfold Span.sufficient; decide +kernel',
              '  · unfold Charge.Check QForm.amp; decide +kernel']
    dest_term={0:'Or.inl ⟨le_rfl,rfl,rfl⟩',3:'Or.inr (Or.inl ⟨le_rfl,rfl,rfl⟩)',4:'Or.inr (Or.inr ⟨le_rfl,rfl,rfl⟩)'}[dest]
    out+= [f'  · refine ⟨(plan.a {dest}).l,input.line{dest} plan,input.d{dest},by decide +kernel,',
           f'      {dest_term},?_,?_⟩']
    for j in [1,2]:
        if not p[61+j]:
            out.append(f'    · exact Or.inl {both(j)}')
        else:
            out+=['    · refine Or.inr ⟨by decide +kernel,?_⟩','      intro a ha b hb',
                  '      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb',
                  '      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl']
            out.extend(f'      · exact {hit(j,s,k)}' for s in (1,-1) for k in (1,-1))
    out+=['  · intro k hk',f'    change k+2 < {count+2} at hk',f'    have bound : k < {count} := by omega','    clear hk','    interval_cases k']
    out.extend(f'    · exact r{i}' for i in range(len(qs)-count,len(qs)))
    return '\n'.join(out)+'\n'
