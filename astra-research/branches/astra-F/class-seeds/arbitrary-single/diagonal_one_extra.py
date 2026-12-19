#!/usr/bin/env python3
"""Exhaust the only local diagonal gadget and list seed removal independence circuits."""
from split_incident_flip import *
from collections import Counter,defaultdict,deque

def gadget():
    shape0=(2,2,2);W=list(product(range(1,4),repeat=3))
    D={t:rank1(*t,shape0) for t in W}
    T=D[(1,1,1)]^D[(2,2,2)]
    pool={X for X in combinations(W,3) if xor_words(D[t] for t in X)==T}
    start=set()
    for X in pool:
        if any(sum(u==v for u,v in zip(a,b))==2 for a,b in combinations(X,2)):start.add(X)
    d={x:0 for x in start};todo=deque(start);edges=0
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(3),2):
            for m in range(3):
                if X[i][m]!=X[j][m]:continue
                for a in range(3):
                    if a==m:continue
                    Y=tuple(sorted(map(tuple,flip(X,i,j,m,a))))
                    if not all(all(v) for v in Y):continue
                    assert Y in pool
                    edges+=1
                    if Y not in d:d[Y]=d[X]+1;todo.append(Y)
    assert len(d)==len(pool)
    return {'solutions':len(pool),'direct_splits':len(start),'flip_distance_histogram':dict(Counter(d.values())),'directed_edges':edges,'states_with_distance':[(X,d[X]) for X in sorted(d)]}

def seeds(n):
    S=read(n)
    out={}
    for k in (3,4,5):
        loops=[]
        for m in range(3):
            a=[t[m] for t in S]
            P=defaultdict(list)
            for i,j in combinations(range(47),2):P[a[i]^a[j]].append((i,j))
            if k==3:
                C={tuple(sorted((b,i,j))) for b in range(47) for i,j in P[a[b]] if b not in (i,j)}
            elif k==4:
                C={tuple(sorted(x+y)) for W in P.values() for x,y in combinations(W,2) if len(set(x+y))==4}
            else:
                C={tuple(sorted((i,j,l)+X)) for i,j,l in combinations(range(47),3) for X in P[a[i]^a[j]^a[l]] if len(set((i,j,l)+X))==5}
            loops.append(C)
        out[k]={'zero_xor_sets_by_mode':[len(x) for x in loops],'union':len(set.union(*loops))}
    return out
if __name__=='__main__':
    A=gadget();B={n:seeds(n) for n in ('AT47','KM47','C3','C4','C5')}
    print({k:v for k,v in A.items() if k!='states_with_distance'},flush=True)
    for n,z in B.items():print(n,z,flush=True)
    (H/'diagonal_one_extra_gadgets_and_seed_circuits.json').write_text(json.dumps({'gadget':A,'seeds':B},separators=(',',':'))+'\n')
