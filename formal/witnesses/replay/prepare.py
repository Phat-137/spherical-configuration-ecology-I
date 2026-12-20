"""Export the existing integer tests and cone witnesses, without running a search."""
from pathlib import Path
import subprocess as sp
import hashlib, sys, lzma, json, re, os
from collections import Counter

here=Path(__file__).resolve().parent
seven=here.parent/'seven'
cone=here.parent/'compact733'
root=here.parents[2]
sizes={'M712':36,'M714':18,'M715':54,'M733':74}
counts={'M712':1046340,'M714':65014,'M715':220456,'M733':84941770}

def replace(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def instrument(k):
    s=(seven/(k+'.cpp')).read_text()
    s=s.replace('using namespace std;',r'''using namespace std;
ofstream traceOut("trace");
template<class... Ts> void record(const char *name,Ts... xs){
 traceOut<<name; ((traceOut<<" "<<xs),...); traceOut<<"\n";
}''',1)
    s=replace(s,'assert(depth<100);nn++;int c=recv();','assert(depth<100);nn++;int c=recv(); record("N",nn,c);')
    if k=='M712':
        s=replace(s,'if(slope.l>=0){powMax','if(slope.l>=0){record("tail",slope.l,intercept.l,n,tot[n].h);powMax')
        s=replace(s,'assert((times(slope,last)','record("chord",slope.l,intercept.l,n,last,tot[n].h,tot[last].h);assert((times(slope,last)')
    if k=='M714':
        s=replace(s,'if(low.l>0)return 16;','if(low.l>0){record("strict",0,low.l);return 16;}')
        s=replace(s,'if((s0+s1).l<=0)','record("strict",s0.l,s1.l);if((s0+s1).l<=0)')
        s=replace(s,'if(high<0 && low<0)','record("eitherSide",high,low);if(high<0 && low<0)')
        s=replace(s,'if(base(W0,1)<0','record("lower",base(W0,1),base(F.x,4),base(A.x,3),n?base(X,5):0);if(base(W0,1)<0')
        s=replace(s,'if(base(Z,2)+2*nlow<0)','record("lower",base(Z,2)+2*nlow,D1.l,-A.dy.h,-F.dy.h);if(base(Z,2)+2*nlow<0)')
    if k=='M715':
        s=replace(s,'if((c0+c1).l<=0)','record("strict",c0.l,c1.l);if((c0+c1).l<=0)')
        s=replace(s,'auto hh=[&](L w){',r'''auto saveKink=[&](int right,L w){
             traceOut<<"kink "<<right<<" "<<w<<" "<<c1.l<<" "<<(w>=0?c0.h:c0.l);
             for(int j=0;j<12;j++)traceOut<<" "<<g[j]<<" "<<th[j]<<" "<<tl[j];
             traceOut<<"\n";
           };
           auto hh=[&](L w){saveKink(1,w);''')
        s=replace(s,'auto ll=[&](L w){','auto ll=[&](L w){saveKink(0,w);')
        s=replace(s,'if(at(Yh,3)<0','record("lower",at(Yh,3),at(Pp,2),at(Z),at(X,1));if(at(Yh,3)<0')
        s=replace(s,'if(t<0&&(at(w0)<0))','if(t<0)record("extra",at(w0),D1.l,pa.l,na.l);if(t<0&&(at(w0)<0))')
    return s

def cpp(file):
    sp.run(['clang++','-std=c++20','-O3','-ffp-contract=off','-UNDEBUG',str(file),'-o','check'],check=True)

def prepare7(k):
    raw=lzma.decompress((seven/(k+'.tree.xz')).read_bytes())
    assert hashlib.sha256(raw).hexdigest()==(seven/(k+'.txt')).read_text().split()[2]
    Path('input.tree').write_bytes(raw)
    Path('check.cpp').write_text(instrument(k))
    cpp('check.cpp')
    sp.run(['./check','read','input.tree'],check=True)
    # Keep every comparison for a given node in a single shard.
    buckets=[(Path('parts')/str(i)/'rows').open('w') for i in range(sizes[k])]
    loads=[0]*len(buckets)
    stats=Counter()
    node=0
    for line in Path('trace').open():
        op,rest=line.split(' ',1)
        if op=='N':
            idx,tag=map(int,rest.split())
            node+=1
            assert idx==node
            if tag<100: dest=min(range(len(loads)),key=loads.__getitem__)
            continue
        stats[op]+=1
        if op=='extra':line=line.replace('extra','lower')
        buckets[dest].write(f'{node} {tag} '+line)
        loads[dest]+=len(line)
    for f in buckets:f.close()
    n={'M712':stats['chord']+stats['tail'],'M714':stats['strict']+stats['lower']//2-3460,
       'M715':stats['strict']}[k]
    if k=='M715':
        n+=stats['lower']
    print(k,stats,node,n,flush=True)
    assert n==counts[k] and node=={'M712':529075,'M714':161912,'M715':419564}[k]

def prepare8():
    sp.run([sys.executable,str(cone/'cone.py'),'work'],cwd=Path.cwd(),check=True)
    sp.run([sys.executable,str(cone/'archive.py'),'get','cone.bin'],check=True)
    p=Path('work/cone733.cpp')
    s=p.read_text()
    a=s.index(' logging=!prefix.empty()')
    b=s.index(' if(!logging)return;',a)
    s=s[:a]+' logging=true;\n'+s[b:]
    s=replace(s,'string f=prefix+to_string(id);','string f=prefix+to_string((id-1)/512)+"/"+to_string(id);')
    p.write_text(s)
    cpp(p)
    sp.run(['./check','--check',str(root/'论文全文/cert/mirror/regions/force.tree'),'read','cone.bin','parts/'],check=True)
    plan=json.loads((here/'blocks.json').read_text())
    total=cuts=pairs=0
    for i,b in enumerate(plan):
        d=Path('parts')/str(i)
        rows=0
        for leaf in range(b['first'],b['last']+1):
            with (d/f'{leaf}.log').open() as f:
                n=int(next(f).split()[1])
                m=sum(1 for _ in f)-9*n
                assert m>=0
                rows+=n*m
                pairs+=m
            cuts+=sum(1 for _ in (d/f'{leaf}.cuts').open())
        assert rows==b['rows'],(i,rows,b)
        total+=rows
    print(total,cuts,pairs)
    assert (total,cuts,pairs)==(84941770,1093030,2690115)

if __name__=='__main__':
    k=sys.argv[1]
    for i in range(sizes[k]):(Path('parts')/str(i)).mkdir(parents=True)
    if k=='M733':prepare8()
    else:prepare7(k)
