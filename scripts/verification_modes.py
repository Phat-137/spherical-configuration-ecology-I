"""Source of truth for the three verification modes."""
from pathlib import Path
import json,re

tasks=json.loads(Path('formal/tasks.json').read_text(encoding='utf8'))['tasks']
mixed={'M528','M529'}
upstream={'M593','M594','M595'}
large={k for k,v in tasks.items() if v['tag']=='Lean 大数值证书'}
boundary=large|mixed|upstream
direct={'M712','M714','M715','M733'}
groups={k:[k] for k in sorted(direct)}
groups['eight']=sorted(upstream)
groups['seven']=['M637','M638']
# Keep each theorem intact. Balance restored helper module counts.
bins=[[] for _ in range(6)]
sizes=[0]*len(bins)
def weight(k):
    return 1+sum(1 for _ in Path('formal/SphereWork',k).rglob('*.lean'))
for k in sorted(boundary-set(sum(groups.values(),[])),key=lambda k:(-weight(k),k)):
    i=sizes.index(min(sizes))
    bins[i].append(k)
    sizes[i]+=weight(k)
groups.update({f'group{i}':v for i,v in enumerate(bins)})
assert sorted(sum(groups.values(),[]))==sorted(boundary)
assert len(tasks)==470 and len(large)==46

def conditional(src):
    prefix,body=src.split('theorem inputs : Core where')
    fields=[]
    for k in sorted(boundary):
        prefix=prefix.replace(f'import SphereProofs.{k}\n','')
        fields.append(f"  {k.lower()} : {tasks[k]['type']}")
        assert body.count('@Sphere.Proofs.verified'+k)==1
        body=body.replace('@Sphere.Proofs.verified'+k,'cert.'+k.lower())
    for k in ('inputs','otherInputs'):
        body=body.replace(' '+k+'\n',' ('+k+' cert)\n')
    for k in ('finalMain','finalFull','otherInputs'):
        body=body.replace('theorem '+k+' :','theorem '+k+' (cert : Certificates) :')
    s=prefix+'structure Certificates : Prop where\n'+'\n'.join(fields)+'\n\ntheorem inputs (cert : Certificates) : Core where'+body
    return s.replace('Sphere.Delivered','Sphere.Conditional')

if __name__=='__main__':
    import sys
    if sys.argv[1]=='matrix':
        m=sys.argv[2]
        print(json.dumps(list(groups) if m=='numeric' else ['analytic',*groups,'full'] if m=='all' else [m]))
    else:
        print(conditional(Path('formal/SphereChecks/FinishFull.lean.in').read_text(encoding='utf8')),end='')
