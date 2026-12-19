"""Enumerate and verify nearby rectangular MM tapes for cross-span exchanges."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
import random
from collections import defaultdict,Counter
root=Path('.')
def load(p):
    return json.loads(root.joinpath(p).read_text())['pool']
seen={}
def add(t,src):
    t=tuple(map(tuple,t))
    assert len(t)==33 and calc(t)==target and all(all(x) for x in t)
    z=tuple(sorted(t))
    seen.setdefault(z,{'terms':t,'src':src})
L=root.joinpath('binary425-D161-near-residual-pairspan-recovery-final.log').read_text().splitlines()
for q,l in enumerate(L):
    if l.startswith('NEW33 '):add([list(map(int,s.split())) for s in L[q+1:q+34]],['D161',*map(int,l.split()[1:3])])
for i,r in enumerate(load('binary425-D119-exact-pairspan-neighbor-pool.json')):add(r['terms'],['D119',i])
G=defaultdict(list)
for i,r in enumerate(load('binary425-D142-exact-oblique-rank33-pool.json')):G[r['source_id']].append((i,r))
rng=random.Random(14451)
for z in G.values():
    for i,r in rng.sample(z,min(21,len(z))):add(r['terms'],['D142',i])
S=list(seen.values())
print('nodes',len(S),Counter(r['src'][0]for r in S),flush=True)
plan=[];F=[]
for h in range(3):
    i=(h+1)%3;j=(h+2)%3
    labels={}
    def key(t):
        R=set((a[i],a[j])for a in t)
        return sum(1<<labels.setdefault(x,len(labels))for x in R)
    Q=[key(r['terms'])for r in S]
    combos=defaultdict(list)
    for i in range(len(S)):
        for j in range(i):
            q=Q[i]|Q[j]
            n=q.bit_count()
            if n<=33 or n>42 or q==Q[i] or q==Q[j]:continue
            combos[n].append((i,j,h,q))
    for n,z in sorted(combos.items()):
        rng.shuffle(z);done=set();g=Counter()
        for i,j,h,q in z:
            if q in done:continue
            if g[i]>=7 and g[j]>=7:continue
            done.add(q);g[i]+=1;g[j]+=1
            F.append((i,j,h,n))
            if len(done)>=900:break
        print('axis',h,'size',n,'distinct sampled',len(done),'total',len(z),flush=True)
root.joinpath('binary425-D163-cross-chart-union-input.json').write_text(json.dumps({'pool':S,'plan':F},separators=(',',':'))+'\n')
with root.joinpath('binary425-D163-cross-chart-union-input.txt').open('w')as f:
    print(len(S),len(F),file=f)
    for r in S:
        for t in r['terms']:print(*t,file=f)
    for t in F:print(*t,file=f)
print('plan',len(F),flush=True)
