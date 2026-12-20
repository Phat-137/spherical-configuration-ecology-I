from pathlib import Path
import re

def link(src, build, analytic=False):
    root = Path(__file__).resolve().parents[1]/'formal'
    pattern = r'(?m)^import (Sphere(?:Work|Proofs)\.[\w.]+)'
    def read(m):
        return (root/(m.replace('.', '/')+'.lean')).read_text(encoding='utf-8-sig')
    shared = set()
    def collect(m):
        if m not in shared:
            shared.add(m)
            for dep in re.findall(pattern,read(m)):
                collect(dep)
    if not analytic:collect('SphereProofs.M528')
    copies = {f'SphereProofs.M{k}' for k in (101,102,110,129,130,501,517,531)}
    if analytic:copies.clear()
    memo = {}
    def route(m):
        if analytic and not m.startswith(('SphereWork.M452.', 'SphereProofs.M452')):return m
        if m in memo:return memo[m]
        if m in copies:return 'SphereProofs.M528'
        if m=='SphereWork.M452.SmoothSeries':return 'Mathlib.Analysis.Calculus.SmoothSeries'
        if m not in ('SphereProofs.M452','SphereWork.M452.Positivity','SphereWork.M452.Curvature') and not re.match(r'Sphere(?:Work|Proofs)\.M52[34679]\b',m):return m
        k = int(m.split('.')[1][1:])
        target = m.replace('SphereWork.M529','SphereWork.M528.M529reuse') if k==529 else m.replace('SphereWork.', 'SphereWork.M528.M529reuse.Numeric.' if k<526 else 'SphereWork.M528.')
        if m=='SphereWork.M529.Contact.VertexFinal':target='SphereWork.M528.M529reuse.ContactV.Final'
        if target in shared:return target
        s=read(m)
        if m in ('SphereProofs.M523','SphereProofs.M524'):
            arg=517 if k==523 else 523
            s=f"""import SphereWork.M528.M529reuse.Numeric.M{k}Proof
namespace Sphere.Proofs
open Sphere.Tasks
theorem verifiedM{k} (_ : M{arg}) : M{k} := M529Work.Numeric.M{k}_proved
end Sphere.Proofs
"""
        else:
            s=re.sub(pattern,lambda a:'import '+route(a[1]),s)
        name='Linked.'+m
        build(name,s)
        memo[m]=name
        return name
    return re.sub(pattern,lambda a:'' if a[1] in copies else 'import '+route(a[1]),src)
