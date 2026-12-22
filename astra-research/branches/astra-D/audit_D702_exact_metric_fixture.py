"""Finite exact coded corridor metric; near-edges ignore mode bit costs deliberately."""
from collections import defaultdict,deque
from itertools import combinations,product
import json

def run(m,cyclic=False):
    P=1<<m
    L=2*m
    k=1
    cw={sum(((x>>j)&1)*(3<<(2*j)) for j in range(m)):x for x in range(P)}
    M={}
    def pack(a):return sum(x<<(L*i) for i,x in enumerate(a))
    for mode in (-1,0,1,2):
        ix=[i for i in range(3) if i!=mode]
        for Ws in product(cw,repeat=len(ix)):
            vals=tuple(cw[w] for w in Ws)
            good=lambda x,y:abs(x-y)<=1 or (cyclic and abs(x-y)==P-1)
            if not all(good(x,y) for x,y in combinations(vals,2)):continue
            for z in range(1<<L) if mode>=0 else [0]:
                a=[z]*3
                for i,w in zip(ix,Ws):a[i]=w
                M[mode,pack(a)]=max(vals)
    by=defaultdict(list)
    for mode,w in M:by[w].append(mode)
    checked=0;worst=0
    for (mode,w),value in M.items():
        for d in [0]+[1<<i for i in range(3*L)]:
            p=w^d
            for t in by[p]:
                q=M[t,p]
                worst=max(worst,abs(value-q))
                checked+=1
                if not cyclic:assert abs(value-q)<=1
    start=(-1,0)
    Q=deque([(start,0)]);seen={start}
    while Q:
        st,j=Q.popleft();mode,w=st
        if M[st]==P-1:
            if not cyclic:assert j>=P-1
            return dict(m=m,tape_fixture_states=len(M),near_edges=checked,
                        maximum_frozen_index_jump=worst,
                        shortest_metric_relaxation_first_target=j,
                        wraparound_control=cyclic)
        for d in [0]+[1<<i for i in range(3*L)]:
            p=w^d
            for t in by[p]:
                q=(t,p)
                if q not in seen:seen.add(q);Q.append((q,j+1))
    raise AssertionError('target not attained')

print(json.dumps([run(2),run(3),run(4),run(4,True)],indent=2))
