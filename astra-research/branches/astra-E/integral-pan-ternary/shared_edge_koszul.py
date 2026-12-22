#!/usr/bin/env python3
"""Immutable Koszul blocks for a single triangle with arbitrary shared-edge repair."""
from triple_scan import T,A
from triple_koszul import reduce
from itertools import product,combinations
import json
p=101
L=list(product(range(2),range(2),A))
outside=[i for i,(a,b,ij)in enumerate(L)if set(ij)!={0,1}]
inside=sorted(set(range(24))-set(outside))
J=[]
for a in range(3):
    K=outside+inside
    picks=reduce([{j:t[a][k]for j,k in enumerate(K)}for t in T],24,p)
    assert len(picks)==14 and sum(i<len(outside)for i in picks)==12
    J.append([K[i]for i in picks])
Q=[[[t[a][k]for k in J[a]]for a in range(3)]for t in T]
for j in range(1,5):
    q=14;L=list(combinations(range(q),j));R=list(combinations(range(q),j+1))
    Rk={I:k for k,I in enumerate(R)}
    freecols=[(B<12 or (12 in I and 13 in I)) for I in L for B in range(q)]
    freerows=[(C<12 or (12 not in I and 13 not in I)) for I in R for C in range(q)]
    X=[{}for _ in range(len(L)*q)]
    for U,V,W in Q:
      for i,I in enumerate(L):
       Uc=[(Rk[tuple(sorted((*I,u)))]*q,c*(-1)**sum(k<u for k in I))for u,c in enumerate(U)if c and u not in I]
       for v,b in enumerate(V):
        if not b:continue
        P=X[i*q+v]
        for x,a in Uc:
         for w,c in enumerate(W):
          if c:P[x+w]=P.get(x+w,0)+a*b*c
    G=[{i:v for i,v in z.items()if freerows[i]}for z in X]
    r0=len(reduce(G,len(R)*q,p));r1=len(reduce([z for z,r in zip(X,freecols)if r],len(R)*q,p))
    r2=len(reduce([z for z,r in zip(G,freecols)if r],len(R)*q,p))
    from math import comb
    low=r0+r1-r2
    print(json.dumps(dict(j=j,immutable=low,const_rows=r0,const_columns=r1,intersection=r2,
                          arbitrary_shared_edge_repair_border_lower=(low+comb(13,j)-1)//comb(13,j),
                          target_for_15=15*comb(13,j))),flush=True)
