from fractions import Fraction as F
from itertools import product,combinations
from math import comb
from collections import Counter
import json
C=Counter()
def ck(key,x):
    assert x,key
    C[key]+=1
def posets(n):
    E=list(combinations(range(n),2))
    for mask in range(1<<len(E)):
        R={(i,i) for i in range(n)}|{e for q,e in enumerate(E) if mask>>q&1}
        if all((i,k) in R for i,j in R for x,k in R if x==j):
            yield R
def check_poset(n,R,K):
    maps=[g for g in product(range(K+1),repeat=n) if all(g[i]<=g[j] for i,j in R)]
    Q=list(product(range(n),range(1,K+1)))
    def le(a,b): return (b[0],a[0]) in R and a[1]<=b[1]
    def ideal(g): return frozenset((i,j) for i,j in Q if j<=g[i])
    def all_ideals(A):
        A=list(A); pre=[sum(1<<i for i,x in enumerate(A) if le(x,y)) for y in A]
        for mask in range(1<<len(A)):
            if all(not(mask>>i&1) or pre[i]&mask==pre[i] for i in range(len(A))):
                yield frozenset(x for i,x in enumerate(A) if mask>>i&1)
    ck('grid ideal bijection',set(map(ideal,maps))==set(all_ideals(Q)))
    # All pin sets, all feasible assignments.
    for mask in range(1<<n):
        inds=[i for i in range(n) if mask>>i&1]
        fibers={}
        for g in maps: fibers.setdefault(tuple(g[i] for i in inds),[]).append(g)
        for vals,gs in fibers.items():
            pins=dict(zip(inds,vals))
            D0=[(i,j) for i,j in Q if i in pins and j<=pins[i]]
            U0=[(i,j) for i,j in Q if i in pins and j>pins[i]]
            D={a for a in Q if any(le(a,b) for b in D0)}
            U={a for a in Q if any(le(b,a) for b in U0)}
            free=set(Q)-D-U
            ck('forced sets disjoint',not D&U)
            ck('pin ideal bijection',{ideal(g) for g in gs}=={frozenset(D)|J for J in all_ideals(free)})
            ck('completion count',bool(free)==(len(gs)>1))
            if not free: continue
            central=[(i,j) for i,j in free if F(1,8)<=F(sum(g[i]>=j for g in gs),len(gs))<=F(7,8)]
            ck('central membership',bool(central))
            x,j=min(central); counts=Counter(g[x] for g in gs)
            for s in range(4):
                for successes in range(s+1):
                    probs={v:F(1,4)+F(v,2*K) for v in counts}
                    ll={v:p**successes*(1-p)**(s-successes) for v,p in probs.items()}
                    # Previous labels depend only on pinned value, never unpinned grid coordinates.
                    Z=sum(ll[g[x]] for g in gs)
                    posterior=[ll[g[x]]/Z for g in gs]
                    ck('posterior normalized',sum(posterior)==1)
                    mean=sum(w*probs[g[x]] for g,w in zip(gs,posterior))
                    var=sum(w*(probs[g[x]]-mean)**2 for g,w in zip(gs,posterior))
                    ck('posterior mean range',F(1,4)<=mean<=F(3,4))
                    for a in (F(0),F(1,3),mean,F(1)):
                        risk=sum(w*(a-probs[g[x]])**2 for g,w in zip(gs,posterior))
                        ck('variance projection',risk==var+(a-mean)**2)
                    ck('KL chi-square bound guard',mean*(1-mean)>=F(3,16))
                    for v,cnt in counts.items():
                        group=[w for w,g in zip(posterior,gs) if g[x]==v]
                        m=sum(group)
                        ck('uniform after exact pin',m>0 and all(w/m==F(1,cnt) for w in group))
for n in range(1,5):
    for R in posets(n):
        for K in range(1,4 if n<=3 else 3): check_poset(n,R,K)
ck('entropy error rational bound',F(2,2**10-1)+F(20,2**32-1)<F(1,100))
ck('entropy margin',F(3,16)/2>F(1,100))
for r in range(1,1001): ck('rounding exponent',(F(r)-F(1,2))**2>=F(r,4))
for T in range(1,1000):
    for K in range(1,32):
        u=F(T,K*K)
        if u>=512: ck('block floor',T//(256*K*K)>=u/512)
        if K>=2: ck('adjacent scale',F(9,4)*T/(K-1)**2<=9*u)
print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
