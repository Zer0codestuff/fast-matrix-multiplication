#!/usr/bin/env python3
"""All-distinct undirected-edge coefficients of the Pan 2-fine block."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from triple_scan import T,A,rk
from itertools import product,permutations
import json

arc=[u for f,g,u in product(range(2),range(2),A)]
fine=[(f,g) for f,g,u in product(range(2),range(2),A)]
E=[tuple(sorted(a)) for a in arc]
M=[(0,2,4,7,8,10,13,14),(1,3,5,6,9,11,12,15)]
Db=[(0,1),(1,2),(2,0)]
O=[tuple(j for j,a in enumerate(arc) if (a in Db)==(i==0)) for i in range(2)]
N=0;ok=0
for i,j,k in product(range(24),repeat=3):
    if len({E[i],E[j],E[k]})!=3:continue
    V=(i,j,k);N+=1
    x=[arc[i] for i in V];f=[fine[i] for i in V]
    q=int(all(x[l][1]==x[(l+1)%3][0] and f[l][1]==f[(l+1)%3][0] for l in range(3)))
    for p in range(2):
        s=sum(T[t][0][i]*T[t][1][j]*T[t][2][k]for t in M[p])
        expect=q if all(i in O[p] for i in V) else 0
        assert s==expect,(V,p,s,expect)
        ok+=s
print(json.dumps(dict(distinct= N,ordered_trace_ones=ok,
                      both_orientations_exact=True)))
# Fix the edge in one mode, and ask whether that mode admits
# lost-slot recovery from the projection of original other-mode dyads.
for p,m in product(range(2),range(3)):
    b,c=(m+1)%3,(m+2)%3
    d={}
    for e in sorted(set(E)):
        coords=[(i,j)for i,j in product(O[p],repeat=2)
                if len({E[i],E[j],e})==3]
        V=[[T[t][b][i]*T[t][c][j] for i,j in coords] for t in M[p]]
        k=rk(V)
        d[''.join(map(str,e))]={'rank':k,'recoverable_slots':[t for a,t in enumerate(M[p])if rk(V[:a]+V[a+1:])==k and any(V[a])],
                                'zero_slots':[t for a,t in enumerate(M[p])if not any(V[a])]}
    print(json.dumps(dict(orientation=p,changed_leg=m,groups=d)))
