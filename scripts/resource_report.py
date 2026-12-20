"""Persist per-job and aggregate Linux resource measurements."""
from pathlib import Path
import json,os,subprocess,collections
def api(q):
    return json.loads(subprocess.check_output(['gh','api',q]))
rid=os.environ['GITHUB_RUN_ID']
repo=os.environ['GITHUB_REPOSITORY']
prefix=f'repos/{repo}/actions/runs/{rid}/jobs?per_page=100&page='
jobs=[]
for p in range(1,100):
    a=api(prefix+str(p))
    jobs.extend({k:v[k] for k in ['id','name','status','conclusion','started_at','completed_at','html_url']} for v in a['jobs'])
    if len(jobs)>=a['total_count']:break
rows={}
for f in Path('measure').glob('metrics-*/metrics.json'):
    rows[f.parent.name]=json.loads(f.read_text())
peak={k:max((r['peak'].get(k,0) for r in rows.values()),default=None) for k in ['host_used','cgroup_current','disk_used']}
peak['disk_growth']=max((r['peak_disk_growth'] for r in rows.values()),default=None)
events={k:sum(r['delta'][k] for r in rows.values() if k in r['delta']) for k in set().union(*(r['delta'] for r in rows.values()))}
report=dict(run=rid,sha=os.environ['GITHUB_SHA'],jobs=jobs,samples=rows,peak_bytes=peak,events=events)
Path('performance.json').write_text(json.dumps(report,indent=2))
with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:
    print('### Runner metrics',len(rows),'reports for',len(jobs)-1,'jobs (missing reports are not counted as zero)',file=f)
    print('Peak bytes',peak,'\n\nEvent deltas',events,file=f)
    print('\n|Job|Host MiB|Cgroup MiB|Disk growth MiB|OOM|OOM kills|\n|---|---:|---:|---:|---:|---:|',file=f)
    def mib(n):return round(n/1048576) if n is not None else 'NA'
    for name,r in sorted(rows.items()):
        print('|',name,mib(r['peak']['host_used']),mib(r['peak'].get('cgroup_current')),mib(r['peak_disk_growth']),r['delta'].get('oom','NA'),r['delta'].get('oom_kill','NA'),'|',sep='|',file=f)
