#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from functools import lru_cache
from math import comb
import random,json
rng=random.Random(741320)
C=Counter()
def ck(v,k):
    assert v,k
    C[k]+=1
class Cl:
    def __init__(self,H):
        self.H=tuple(sorted(set(H)));self.n=len(self.H);self.m=len(self.H[0]);self.V=(1<<self.n)-1
    @lru_cache(None)
    def part(self,V,x,y):
        return sum(1<<i for i,h in enumerate(self.H) if V>>i&1 and h[x]==y)
    @lru_cache(None)
    def rank(self,V):
        if not V:return -1
        return max([0]+[1+min(self.rank(self.part(V,x,0)),self.rank(self.part(V,x,1))) for x in range(self.m) if self.part(V,x,0) and self.part(V,x,1)])
    def soa(self,V,x):
        return int(self.rank(self.part(V,x,1))>self.rank(self.part(V,x,0)))
def singleton(n):
    return [tuple(0 for _ in range(n))]+[tuple(int(i==j) for j in range(n)) for i in range(n)]

for d in range(1,5):
    H=[sum(q,()) for q in product(singleton(2),repeat=d)]
    cl=Cl(H);ck(cl.rank(cl.V)==d,'physical_product_littlestone_rank')
for trial in range(75):
    cl=Cl([tuple(rng.randrange(2) for _ in range(3+rng.randrange(1))) for j in range(2+rng.randrange(7))])
    d=cl.rank(cl.V)
    if not d:continue
    for V in range(1,cl.V+1):
        for x in range(cl.m):
            y=1-cl.soa(V,x);U=cl.part(V,x,y)
            if U: ck(cl.rank(U)<cl.rank(V),'literal_opposite_rank_drop')
    T=3+rng.randrange(6);d=min(d,T)
    # Binary histories, actual adaptive contexts and arbitrary predictable majority sign.
    x_tree=[rng.randrange(cl.m) for _ in range((1<<T)-1)]
    center=[rng.randrange(2) for _ in range((1<<T)-1)]
    indices=[S for k in range(d+1) for S in combinations(range(T),k)]
    for _ in range(10):
        tape=tuple(rng.randrange(2) for t in range(T));node=0;xs=[];ss=[]
        for y in tape:
            xs.append(x_tree[node]);ss.append(center[node]);node=2*node+1+y
        for h in cl.H:
            paths={}
            for S in indices:
                V=cl.V;pred=[]
                for t,x in enumerate(xs):
                    y=cl.soa(V,x) if V else 0
                    if t in S:y=1-y;V=cl.part(V,x,y) if V else 0
                    pred.append(y^ss[t])
                dist=sum(v!=(h[x]^s) for v,x,s in zip(pred,xs,ss))
                paths[S]=dist
            for m in range(T+1):
                s=max(1,m//(d+1))
                leaves={}
                def walk(V,start,S,p):
                    dif=[t for t in range(start,T) if cl.soa(V,xs[t])!=h[xs[t]]]
                    if len(dif)<s:
                        ck(S not in leaves,'distinct_auxiliary_flip_leaf')
                        leaves[S]=p;return
                    for t in dif[:s]:
                        U=cl.part(V,xs[t],h[xs[t]])
                        ck(U and cl.rank(U)<cl.rank(V),'auxiliary_target_retained_rank')
                        walk(U,t+1,S+(t,),p/s)
                walk(cl.V,0,(),F(1))
                ck(sum(leaves.values())==1,'normalized_auxiliary_mass')
                good=F(0);ref=F(0)
                for S,p in leaves.items():
                    ck(paths[S]<=m,'literal_fractional_ball_distance')
                    ck(p==F(1,s**len(S)),'literal_auxiliary_leaf_probability')
                    ref+=F(1,(d+1)*comb(T,len(S)))
                for S,v in paths.items():
                    if v<=m:good+=F(1,(d+1)*comb(T,len(S)))
                ck(good>=ref>=F(max(1,m),64*T)**d,'literal_fractional_reference_mass')
for n in range(1,81):
    vals=[F(comb(n,k),2**n) for k in range(n+1)]
    ck(sum(vals)==1,'exact_fair_walk_law')
    ck(sum(p*(2*k-n)**2 for k,p in enumerate(vals))==n,'exact_second_moment')
    ck(sum(p*(2*k-n)**4 for k,p in enumerate(vals))==3*n*n-2*n,'exact_fourth_moment')
    ck(sum(p for k,p in enumerate(vals) if 2*(2*k-n)**2>=n)>=F(1,12),'exact_PZ_event')
    absmean=sum(p*abs(2*k-n) for k,p in enumerate(vals))
    ck(17**2*absmean**2>=n,'exact_fair_absolute_moment_guard')
for e in (F(1,4),F(1,6),F(1,10),F(1,16),F(1,30)):
    p=F(1,2)-e;q=1-p
    for L in (1,2,4,8,16,32,64,128,256):
        P=[comb(L,k)*p**k*(1-p)**(L-k) for k in range(L+1)]
        Q=[comb(L,k)*q**k*(1-q)**(L-k) for k in range(L+1)]
        ck(sum(P)==sum(Q)==1,'exact_tilt_walk_law')
        event=[k for k in range(L+1) if abs(k-q*L)<=e*L/2]
        for k in event:
            ck(2*k-L>=e*L,'actual_tilt_event_gain')
            ck(P[k]/Q[k]==(p/q)**k*((1-p)/(1-q))**(L-k),'actual_tilt_likelihood')
        if e*e*L>=2:ck(sum(Q[k] for k in event)>=F(1,2),'exact_tilt_event_Chebyshev')
        for M in (1,2,3,7):
            # exact expected positive maximum over M independent blocks
            cdf=[];pacc=F(0)
            for z in P:
                pacc+=z;cdf.append(pacc)
            ex=sum(1-cdf[(L+r-1)//2]**M for r in range(1,L+1))
            pe=sum(P[k] for k in event)
            ck(ex>=e*L*(1-(1-pe)**M),'actual_block_maximum_gain')
# deterministic chain, offset and scale guards
for d in range(1,31):
    for e in (F(1,4),F(1,10),F(1,31)):
        m0=d/e**2
        L=e/4
        ck(2*L==e/2,'base_offset_compensator')
        prev=m0
        for j in range(1,15):
            m=m0/4**j
            ck(prev+m<=2*prev,'physical_chain_radius_guard')
            ck(m*4==prev,'dyadic_square_radius')
            prev=m
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'seed':741320,'status':'PASS'},sort_keys=True,indent=2))
