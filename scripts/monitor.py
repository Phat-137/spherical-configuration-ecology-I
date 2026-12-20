"""Linux runner telemetry. No credentials or process arguments are collected."""
import json,os,sys,time,shutil,subprocess,signal
from pathlib import Path as P
base=P(os.environ['RUNNER_TEMP'])
file=base/'metrics.json'
pid=base/'monitor.pid'
def nums(path):
    try:return {a.rstrip(':'):int(b) for a,b in (l.split()[:2] for l in path.read_text().splitlines() if len(l.split())>=2 and l.split()[1].isdigit())}
    except (OSError,ValueError):return {}
def sample():
    cg=P('/sys/fs/cgroup')/P('/proc/self/cgroup').read_text().split('::')[-1].strip().lstrip('/')
    mem=nums(P('/proc/meminfo'))
    events=nums(cg/'memory.events')
    used=mem['MemTotal']-mem['MemAvailable']
    disk=shutil.disk_usage('.')
    return dict(host_used=used*1024,cgroup_current=int((cg/'memory.current').read_text()) if (cg/'memory.current').is_file() else None,
        oom=events.get('oom'),oom_kill=events.get('oom_kill'),oom_group_kill=events.get('oom_group_kill'),
        host_oom_kill=nums(P('/proc/vmstat')).get('oom_kill'),disk_used=disk.used,disk_free=disk.free)
def monitor():
    pid.write_text(str(os.getpid()))
    first=sample()
    row=dict(start=time.time(),first=first,peak={},delta={},samples=0)
    while True:
        s=sample()
        row.update(last=s,end=time.time(),samples=row['samples']+1)
        for k,v in s.items():
            if v is None:continue
            if 'oom' in k:row['delta'][k]=v-first[k]
            elif k=='disk_free':row['minimum_free']=min(v,row.get('minimum_free',v))
            else:row['peak'][k]=max(v,row['peak'].get(k,0))
        row['peak_disk_growth']=row['peak']['disk_used']-first['disk_used']
        tmp=file.with_suffix('.tmp')
        tmp.write_text(json.dumps(row))
        tmp.replace(file)
        time.sleep(2)
if sys.argv[1]=='start':
    print(sample())
    proc=subprocess.Popen([sys.executable,__file__,'sample'],start_new_session=True,stdout=subprocess.DEVNULL,stderr=open(base/'monitor-error.txt','w'),stdin=subprocess.DEVNULL)
    for _ in range(50):
        if file.exists():break
        if proc.poll() is not None:break
        time.sleep(.1)
    if not file.exists():raise SystemExit((base/'monitor-error.txt').read_text())
elif sys.argv[1]=='sample':monitor()
elif sys.argv[1]=='stop':
    time.sleep(2)
    if pid.exists():
        try:os.kill(int(pid.read_text()),signal.SIGTERM)
        except ProcessLookupError:pass
    print(file.read_text() if file.exists() else (base/'monitor-error.txt').read_text())
elif sys.argv[1]=='run':
    def report():
        try:
            row=json.loads(file.read_text())
            def mib(values):
                return {k:v//1048576 for k,v in values.items()
                        if v is not None and k in ('host_used','cgroup_current','disk_free')}
            print('[resources] MiB',mib(row['last']),'peak MiB',mib(row['peak']),
                  'OOM delta',row['delta'],'sample age (s)',round(time.time()-row['end']),flush=True)
        except (OSError,ValueError,KeyError) as exc:
            print('::warning::Telemetry unavailable:',exc,flush=True)
    def evidence():
        s=sample()
        baseline=json.loads(file.read_text())['first']
        return {k:s[k]-baseline[k] if s[k] is not None and baseline.get(k) is not None else None
                for k in ('oom','oom_kill','oom_group_kill','host_oom_kill')}
    def emit(events):
        if events.get('oom_kill') or events.get('oom_group_kill'):
            state='job cgroup OOM kill recorded'
        elif events.get('oom'):
            state='job cgroup OOM recorded'
        elif events.get('host_oom_kill'):
            state='host OOM kill recorded; victim unknown'
        elif None in events.values():
            state='incomplete counters'
        else:
            state='no OOM observed so far'
        print('[OOM]',state,events,'UTC',time.strftime('%FT%TZ',time.gmtime()),flush=True)
    previous=evidence()
    emit(previous)
    report()
    child=subprocess.Popen(sys.argv[2:])
    def forward(sig,frame):
        child.send_signal(sig)
        print('[resources] received signal',sig,flush=True)
        emit(evidence())
        report()
    for sig in (signal.SIGTERM,signal.SIGINT):
        signal.signal(sig,forward)
    deadline=time.monotonic()+15
    while True:
        try:
            code=child.wait(timeout=.5)
        except subprocess.TimeoutExpired:
            code=None
        events=evidence()
        if events!=previous or code is not None:
            emit(events)
            previous=events
            report()
        if code is not None:
            break
        if time.monotonic()>=deadline:
            report()
            deadline=time.monotonic()+15
    sys.exit(code if code>=0 else 128-code)
