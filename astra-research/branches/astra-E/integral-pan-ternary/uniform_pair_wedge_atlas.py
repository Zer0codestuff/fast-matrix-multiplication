#!/usr/bin/env python3
"""Support-triangular all-cluster proof; q≤6 exact modular pivots."""
from cluster_koszul import assemble
from triple_koszul import reduce
from itertools import product,combinations,permutations
import json,sys
def compute(q):
    tri=list(combinations(range(q),3))
    TT,dim=assemble(tri,(1,)*len(tri));size=dim**2
    supports=[(1<<i)|(1<<j)for p,b,(i,j)in product(range(2),range(2),permutations(range(q),2))]
    full=(1<<q)-1
    H=[sum(1<<i for i in t)for t in tri]
    J=[(t,u)for t,u in combinations(range(len(TT)),2)if H[t//16]|H[u//16]==full]
    def wedge(U,V):
        Z={}
        for i,x in U.items():
            for j,y in V.items():
                if i!=j:
                    f=(min(i,j),max(i,j));Z[f]=Z.get(f,0)+(x*y if i<j else -x*y)
        return tuple((i*dim+j,z,supports[i]|supports[j]) for (i,j),z in Z.items()if z)
    Q=[[wedge(TT[t][a],TT[u][a])for t,u in J]for a in range(3)]
    p=int(sys.argv[1]) if len(sys.argv)>1 else 101
    for a,b in combinations(range(3),2):
        N=[{i*size+j:x*y for i,x,h in U for j,y,k in V if h|k==full}for U,V in zip(Q[a],Q[b])]
        rk=len(reduce(N,size**2,p))
        print(json.dumps(dict(width=q,axes=(a,b),columns=len(N),rank=rk,prime=p,exact_Q_independent=rk==len(N))),flush=True)
for q in range(3,7):compute(q)
