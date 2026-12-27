#!/usr/bin/env python3
from itertools import product
from collections import Counter
from fractions import Fraction as F
import random,json
rng=random.Random(121927)
c=Counter()

def coarse_schedule(side,D,T):
    P=list(product(range(side),repeat=D)); seq=[]
    for t in range(T):
        edges=[]
        for p in P:
            for k in range(D):
                q=list(p);q[k]+=1
                if q[k]<side and rng.randrange(3)==0:edges.append((p,tuple(q)))
        # transfer old scalar in both directions for each edge; each cell can
        # use its previous word plus inbox after the tick, with bounded degree.
        active={p for p in P if rng.randrange(3)!=0}
        seq.append((edges,active))
    return P,seq

def same_step(state,edges,active):
    inbox=Counter()
    for p,q in edges:inbox[q]+=state[p];inbox[p]+=state[q]
    return {p:(3*x+inbox[p] if p in active else x+inbox[p])%1000003 for p,x in state.items()}

def throttle(P,seq,initial,budget):
    state=dict(initial);base=dict(initial);physical=0;hops=0;work=0;peak=0
    for edges,active in seq:
        base=same_step(base,edges,active)
        inbox=Counter();tickcost=len(edges)*2+len(active|{p for edge in edges for p in edge})
        # edge color by axis and residue; each color a matching
        groups={}
        for p,q in edges:
            ax=next(k for k in range(len(p)) if p[k]!=q[k]);groups.setdefault((ax,p[ax]%2),[]).append((p,q))
        for group in groups.values():
            width=max(1,budget//2)
            for lo in range(0,len(group),width):
                batch=group[lo:lo+width];seen=set()
                for p,q in batch:
                    assert p not in seen and q not in seen and sum(abs(a-b) for a,b in zip(p,q))==1
                    seen|={p,q};inbox[q]+=state[p];inbox[p]+=state[q];hops+=2
                assert len(seen)<=budget;peak=max(peak,len(seen));physical+=1
        targets=sorted(active|set(inbox));next_state=dict(state)
        for lo in range(0,len(targets),budget):
            batch=targets[lo:lo+budget]
            for p in batch:next_state[p]=((3*state[p] if p in active else state[p])+inbox[p])%1000003;work+=1
            physical+=1;peak=max(peak,len(batch))
        state=next_state;assert state==base
        c['literal_state_cells']+=len(state)
    expected_hops=sum(2*len(edges) for edges,_ in seq)
    expected_work=sum(len(active|{p for edge in edges for p in edge}) for edges,active in seq)
    assert hops==expected_hops and work==expected_work and peak<=budget
    D=len(P[0]);assert physical<=len(seq)*(2*D+1)+4*(hops+work)//budget+4
    c['literal_hops']+=hops;c['literal_active_actions']+=work;c['physical_ticks']+=physical;c['peak_budget_checks']+=1
for D in (2,3):
    for side in (2,3,4):
        for _ in range(12):
            P,seq=coarse_schedule(side,D,8);initial={p:rng.randrange(100) for p in P}
            for B in (2,3,4,7,12,32):throttle(P,seq,initial,B)

def om(a,b,c):
    a,b,c=sorted(map(F,(a,b,c)),reverse=True)
    if c==0 or c*(a+b)<=a*b:return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)
for _ in range(20000):
    a,b,c0=sorted([F(rng.randrange(25),4) for _ in range(3)],reverse=True)
    if a+b==0:continue
    G=a+b;D=rng.choice((2,3));e=F(rng.randrange(80),4);rho=F(rng.randrange(40),4);t=F(rng.randrange(30),4)
    ee=min(e,rho+t)
    if ee>=G+2*c0/D and t>=G/D:
        u=min(G,D*(ee-G));q=min(b,u/2);p=u-q;work=G-u+om(p,q,c0)
        energy=G+u/D;newtime=max(G/D,energy-rho)
        assert energy<=ee and work<=energy and newtime<=t
        c['effective_budget_feasible_exact']+=1
    else:c['effective_budget_infeasible']+=1
assert F(3)+F(1,3)-F(1)==F(7,3)
print(json.dumps(dict(sorted(c.items())),sort_keys=True,indent=2))
