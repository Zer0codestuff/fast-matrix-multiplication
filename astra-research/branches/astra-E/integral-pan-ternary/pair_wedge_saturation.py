#!/usr/bin/env python3
"""Certify rank-one rays of native dyad spaces by all cross wedges."""
from cluster_koszul import assemble,C
from triple_koszul import reduce
from itertools import combinations
import json,sys
def compute(name):
    TT,dim=assemble(C.get(name,[(0,1,2)]),(1,)*len(C.get(name,[(0,1,2)])))
    def wedge(U,V):
        Z={}
        for i,x in U.items():
            for j,y in V.items():
                if i!=j:
                    f=(min(i,j),max(i,j));Z[f]=Z.get(f,0)+(x*y if i<j else -x*y)
        return {(i*dim+j):z for (i,j),z in Z.items()if z}
    W=[[wedge(T[a],U[a])for T,U in combinations(TT,2)]for a in range(3)]
    p=101
    for a,b in combinations(range(3),2):
        N=[{i*dim**2+j:x*y for i,x in U.items()for j,y in V.items()}for U,V in zip(W[a],W[b])]
        rk=len(reduce(N,dim**4,p))
        print(json.dumps(dict(name=name,pair=(a,b),rows=len(N),rank=rk,exact_Q_independent=rk==len(N))),flush=True)
for k in sys.argv[1:]:compute(k)
