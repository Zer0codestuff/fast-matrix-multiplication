#!/usr/bin/env python3
"""Fast virtual coordinate-cut screen for the already exported large integer parents."""
from collections import defaultdict
from exterior_compile import *

def scan(f):
    d,T=import_seed(f);n=d[0];assert tuple(d)==(n,)*3
    S=[[[0]*n for _ in range(n)]for h in range(3)]
    for z,(_, *F)in enumerate(T):
        bit=1<<z
        for h,G in enumerate(F):
            C=defaultdict(set)
            for q in G:
                i,j=divmod(q,n);C[i].add(j)
            Q=set().union(*C.values())
            if len(Q)==1:
                j=next(iter(Q))
                for i in range(n):S[h][i][j]|=bit
            for i in C:
                W=set().union(*(v for u,v in C.items()if u!=i))
                if len(W)==1:S[h][i][next(iter(W))]|=bit
                elif not W:
                    for j in range(n):S[h][i][j]|=bit
    H=heapq.nsmallest(10,((len(T)-(S[0][i][j]|S[1][j][k]|S[2][k][i]).bit_count(),i,j,k)for i,j,k in product(range(n),repeat=3)))
    for r,*O in H:
        K=tuple(tuple(i for i in range(n)if i!=q)for q in O)
        C=[{n*i+j for i in K[h] for j in K[(h+1)%3]}for h in range(3)]
        assert sum(all(any(i in C[h]for i in F[h])for h in range(3))for w,*F in T)==r
    return dict(source=f.name,parent=n,products=len(T),cuts=n**3,best=H)
if __name__=='__main__':
    for f in map(Path,sys.argv[1:]):print(json.dumps(scan(f)),flush=True)
