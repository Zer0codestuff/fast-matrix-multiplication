#!/usr/bin/env python3
"""Exhaust arbitrary graph slice-space linear sections in F2/F3."""
from itertools import product
from collections import Counter
import json
from pathlib import Path

def rank(m,p):
    m=[list(x) for x in m]; k=0
    if not m:return 0
    for j in range(len(m[0])):
        i=next((i for i in range(k,len(m)) if m[i][j]),None)
        if i is None:continue
        m[k],m[i]=m[i],m[k]; z=pow(m[k][j],-1,p)
        m[k]=[(x*z)%p for x in m[k]]
        for i in range(k+1,len(m)):
            z=m[i][j]
            if z:m[i]=[(a-z*b)%p for a,b in zip(m[i],m[k])]
        k+=1
    return k
def verify(n,p,edges):
    vectors=[a for a in product(range(p),repeat=n) if any(a) and next(x for x in a if x)==1]
    gp={}
    for A in vectors:
        pairs=[]
        for B in vectors:
            if all(not A[i] or not B[j] or (i,j) in edges for i,j in product(range(n),repeat=2)):
                pairs.append(tuple(A[i]*B[j]%p for i,j in sorted(edges)))
        if pairs:gp[A]=pairs
    stats=Counter(); nondiag_survivors=0; good=Counter()
    for M in product(range(p),repeat=n*n):
        evals=[]
        for ix,A in enumerate(gp):
            v=tuple(sum(M[i*n+j]*A[j] for j in range(n))%p for i in range(n))
            q=v[A.index(1)]
            if all(x==q*y%p for x,y in zip(v,A)):evals.append(ix)
        flags=tuple(evals);good[flags]+=1
        rk=rank([v for i,arr in enumerate(gp.values()) if i in flags for v in arr],p)
        stats[rk]+=1
        if rk==len(edges) and any(M[i*n+j] for i,j in product(range(n),repeat=2) if i!=j):
            nondiag_survivors+=1
    full_two=0
    for x,y in product(good,repeat=2):
        fs=set(x)&set(y)
        rr=rank([v for i,arr in enumerate(gp.values()) if i in fs for v in arr],p)
        if rr==len(edges):full_two+=good[x]*good[y]
    return {"n":n,"p":p,"edges":sorted(edges),"matrices":p**(n*n),"rank_histogram":stats,
            "non_diagonal_with_full_span":nondiag_survivors,
            "simultaneous_ordered_pairs_full_span":full_two}
cycle=lambda n:{(i,i) for i in range(n)}|{(i,(i+1)%n) for i in range(n)}
out=[verify(3,2,cycle(3)),verify(3,3,cycle(3)),verify(4,2,cycle(4)),
     verify(2,3,set(product(range(2),repeat=2))),
     verify(3,2,set(product(range(3),repeat=2))-{(i,i) for i in range(3)} )]
assert all(x["non_diagonal_with_full_span"]==0 and
           x["simultaneous_ordered_pairs_full_span"]==x["p"]**(2*x["n"])
           for i,x in enumerate(out) if i!=3)
assert out[3]["non_diagonal_with_full_span"]>0
Path(__file__).with_name("RR-GRAPH-SPERNER-PIVOT-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
