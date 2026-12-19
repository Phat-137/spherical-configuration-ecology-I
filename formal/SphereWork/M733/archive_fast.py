"""Compact bridge generation, reusing checked linear forms and original dyadics."""
from pathlib import Path
import re

def literal(v):
    return f'Int.ofNat (nat_lit {v})' if v>=0 else f'Int.negSucc (nat_lit {-v-1})'

def fasttable(s):
    """Encode only the exact signed integers in the 18 arrays of the leaf table."""
    def raw(m):
        xs=[literal(int(z)) for z in m.group(1).split(',')]
        return 'Array.mk ['+', '.join(xs)+']'
    def table(m):
        body,n=re.subn(r'Array.mk \[([-0-9, ]+)\]', raw,m.group(0))
        if n!=18:raise ValueError(f'expected 18 arrays, received {n}')
        return 'noncomputable '+body
    return re.sub(r'^def table : Table := .*?\]⟩$',table,s,flags=re.M|re.S)

def compact(s,inline=False):
    """Transform an existing bridge or complete leaf file, including conditional trials."""
    if not s:return s
    s=fasttable(s)
    if inline:
        basis=Path(__file__).with_name('ArchiveBasis.lean').read_text(encoding='utf8')
        basis=basis.split('namespace Sphere.M733Proof.Mid.Archive',1)[1].split('end Sphere.M733Proof.Mid.Archive',1)[0].strip()
        s=s.replace('noncomputable def table : Table :=',basis+'\nnoncomputable def table : Table :=')
    else:
        s='import SphereWork.M733.ArchiveBasis\n'+s
    for tag,fn in [('ps','plus'),('ms','minus')]:
        def replace(m):
            old=m.group(2)
            return f'def {tag} : List ℕ := entries {old}\n'+m.group(1)+f'\n  unfold {old} {tag}\n  apply entries_eq'
        pattern=rf'^def {tag} : List ℕ := .*?(^theorem shape{tag} .*? : ([\w.]+\.{fn}) .*? := by) rfl$'
        s,n=re.subn(pattern,replace,s,flags=re.M|re.S)
        if n!=1:raise ValueError(f'expected a single shape{tag} theorem, received {n}')
    return s

def bridge(*args,**kwargs):
    from archive733 import bridge as emit
    return compact(emit(*args,**kwargs))
