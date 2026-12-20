"""Plan cold numerical runs only. Does not execute Lean or submit jobs."""
import argparse,json
from pathlib import Path

def schedule(cost, runners, limit):
    jobs=sorted(((seconds,k,i) for k,v in cost.items() for i,seconds in enumerate(v)),reverse=True)
    if runners<1 or limit<jobs[0][0]:
        raise ValueError('Need at least one runner and room for the longest batch')
    waves=max(1,(sum(t for t,_,_ in jobs)+runners*limit-1)//(runners*limit))
    while True:
        lanes=[dict(seconds=0,batches=[]) for _ in range(waves*runners)]
        for seconds,k,i in jobs:
            lane=min(lanes,key=lambda l:l['seconds'])
            lane['seconds']+=seconds
            lane['batches'].append([k,i])
        if max(l['seconds'] for l in lanes)<=limit:break
        waves+=1
    lanes.sort(key=lambda l:-l['seconds'])
    return [l for l in lanes if l['batches']]

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--runners',type=int,default=20)
    p.add_argument('--minutes',type=int,default=300)
    args=p.parse_args()
    print(json.dumps(schedule(json.loads(Path(__file__).with_name('batch_seconds.json').read_text()),
                              args.runners,args.minutes*60)))
