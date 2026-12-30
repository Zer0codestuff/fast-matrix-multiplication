#!/usr/bin/env python3
from itertools import combinations, product
from fractions import Fraction as F
import json
from collections import Counter
from math import comb

out=Counter()
def subsets_mask(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x
def edges(A):
    aa=set(A)
    return [(x,x^(1<<i)) for x in A for i in range(x.bit_length()) if x>>i&1 and x^(1<<i) in aa]
def shattered(A,n):
    return {j for j in range(1<<n) if len({x&j for x in A})==(1<<j.bit_count())}
def compress(A,n,b):
    # Dictionary from actual original label to present difference support.
    D={s:s^b for s in A}
    before=set(D.values())
    E0=len(edges(before))
    sh0=shattered(before,n)
    while True:
        moving=False
        for i in range(n):
            old=set(D.values())
            p=1<<i
            new={s:(x^p if x&p and x^p not in old else x) for s,x in D.items()}
            nn=set(new.values())
            assert len(nn)==len(old)==len(A)
            assert all(new[s]&~D[s]==0 for s in D)
            assert len(edges(nn))>=len(edges(old))
            assert shattered(nn,n)<=shattered(old,n)
            out["compression_steps"]+=1
            if nn!=old: moving=True
            D=new
        if not moving: break
    C=set(D.values())
    assert all(j in C for x in C for j in subsets_mask(x))
    assert all(D[s]&(s^b)==D[s] and D[s] in sh0 for s in D)
    assert len(edges(C))==sum(x.bit_count() for x in C)>=E0
    out["compression_final"]+=1
    return D
def diameter(Ss,B,n):
    diff={x^y for x in B for y in B}
    return max(j.bit_count() for j in Ss if any(j&d==j for d in diff))
def assignment(A,capacity):
    es=edges(A)
    allowed={x:[(x,k) for k in range(min(capacity[x],len(es)))] for x in A}
    owner={}
    def augment(eidx,seen):
        x,y=es[eidx]
        for sl in allowed[x]+allowed[y]:
            if sl in seen: continue
            seen.add(sl)
            if sl not in owner or augment(owner[sl],seen):
                owner[sl]=eidx
                return True
        return False
    for i in range(len(es)):
        assert augment(i,set())
    assert set(owner.values())==set(range(len(es)))
    used=Counter(x for x,k in owner)
    assert all(x in es[eidx] for (x,k),eidx in owner.items())
    assert all(used[x]<=capacity[x] for x in A)
    out["assigned_edges"]+=len(es)
def proper_obstructions(B,n):
    V=0
    for b in B: V|=b^B[0]
    for s in range(1<<n):
        bad=[j for j in subsets_mask(V) if all((s^b)&j for b in B)]
        if not bad: continue
        U=min(bad,key=lambda j:(j.bit_count(),j))
        assert U.bit_count()>=2
        for i in range(n):
            if U>>i&1:
                assert any((s^b)&U==1<<i for b in B)
                out["proper_single_error_witnesses"]+=1
        inds=[i for i in range(n) if U>>i&1]
        k=len(inds); e=F(1,16*k)
        best=[]
        for z in range(2):
            weights={i:F(1,k) for i in inds}
            weights[inds[z]]-=2*e
            weights[inds[1-z]]+=2*e
            assert sum(weights.values())==1 and min(weights.values())>0
            losses={b:sum((weights[i] for i in inds if (s^b)>>i&1),F(0)) for b in B}
            opt=min(losses.values())
            assert opt==weights[inds[z]]
            good={b for b,l in losses.items() if l<=opt+e}
            assert all((s^b)&U==1<<inds[z] for b in good)
            best.append(good)
            out["proper_rational_gaps"]+=len(losses)
        assert not best[0]&best[1]
        out["proper_obstructions"]+=1
for n in range(1,4):
    allwords=range(1<<n)
    families=[tuple(x for x in allwords if mask>>x&1) for mask in range(1,1<<(1<<n))]
    sh={A:shattered(A,n) for A in families}
    shifts={(A,b):compress(A,n,b) for A in families for b in allwords}
    for B in families: proper_obstructions(B,n)
    for A in families:
        E=len(edges(A))
        for B in families:
            v=diameter(sh[A],B,n)
            distances={x:min((x^b).bit_count() for b in B) for x in A}
            assert E<=sum(distances.values())+v*len(A)
            out["edge_credit_inequalities"]+=1
            # Actual physical compressed supports versus every benchmark.
            b=B[0]; D=shifts[A,b]
            for x in A:
                r=D[x]
                for c in B:
                    assert ((b^c)&r).bit_count()<=v
                    assert (x^c).bit_count()>=r.bit_count()-v
                    out["distance_witnesses"]+=1
            assignment(A,{x:d+v for x,d in distances.items()})
            out["capacity_assignments"]+=1

# Exact deterministic repair checks: all binary benchmark subsets over
# three points, actual source labels, positive rational true and empirical
# laws. The relative error guard uses an exactly squared inequality.
C=4
M0=(100*(C+1))**2
def guard(diff,w,a):
    diff=abs(diff)
    if diff<=C*a: return True
    return (diff-C*a)**2<=C*C*w*a
def patch(src,B,p,ph,a):
    n=len(p)
    def loss(b,p): return sum((p[i] for i in range(n) if (b^src)>>i&1),F(0))
    def dist(b,c,p): return sum((p[i] for i in range(n) if (b^c)>>i&1),F(0))
    L={b:loss(b,p) for b in B}; H={b:loss(b,ph) for b in B}
    if not all(guard(dist(b,c,p)-dist(b,c,ph),dist(b,c,ph),a) and
               guard((L[b]-L[c])-(H[b]-H[c]),dist(b,c,ph),a)
               for b in B for c in B): return
    b0=min(B,key=lambda b:(H[b],b))
    good=[b for b in B if H[b]-H[b0]<=dist(b,b0,ph)/4]
    b1=max(good,key=lambda b:(dist(b,b0,ph),-b))
    w=dist(b1,b0,ph)
    regret=L[b0]-min(L.values())
    if w<M0*a:
        assert guard(regret,M0*a,a)
        out["repair_small"]+=1
    else:
        q=dist(b1,b0,p)
        delta=L[b1]-L[b0]
        assert q>=F(49,50)*w and delta<=F(27,100)*w
        assert regret<=w/25
        repaired=(b0&~(b0^b1))|(src&(b0^b1))
        assert loss(repaired,p)==L[b0]-(q-delta)/2
        assert loss(repaired,p)<=min(L.values())
        out["repair_large"]+=1
    out["repair_pair_guards"]+=len(B)**2
laws=[tuple(F(x,12) for x in (a,b,12-a-b)) for a in range(1,11) for b in range(1,12-a)]
banks=[tuple(range(8)),(0,7),(0,1,3,7),(1,2,4),(1,2,3,4,5,6),(0,1),(0,)]
for p in laws:
    for s in range(8):
        for B in banks:
            for a in (F(1,10**8),F(1,1000)):
                patch(s,B,p,p,a)
            # Tiny physical rational deviations in marginals.
            ph=(p[0]+F(1,10**6),p[1]-F(1,10**6),p[2])
            patch(s,B,p,ph,F(1,10**8))

# Exact coin likelihood TV and moments at square sample sizes.
for k in range(1,10):
    n=k*k; gamma=F(1,16*k); p=F(1,2)+gamma
    pos=[comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
    neg=pos[::-1]
    assert sum(pos)==sum(neg)==1
    tv=sum(abs(x-y) for x,y in zip(pos,neg))/2
    assert tv<F(1,4)
    fair=[F(comb(n,j),2**n) for j in range(n+1)]
    second=sum(w*(2*j-n)**2 for j,w in enumerate(fair))
    fourth=sum(w*(2*j-n)**4 for j,w in enumerate(fair))
    assert second==n and fourth==3*n*n-2*n
    out["biased_coin_cells"]+=n+1
assert out["repair_small"] and out["repair_large"]
print(json.dumps({"checks":dict(sorted(out.items())),"total":sum(out.values())},sort_keys=True,indent=2))
