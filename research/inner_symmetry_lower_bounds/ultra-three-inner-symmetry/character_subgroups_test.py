#!/usr/bin/env python3
"""All linear subgroups of small elementary abelian chart groups."""
from itertools import product,combinations
from collections import Counter
import json
def subs(p,n):
    for k in range(n+1):
        for P in combinations(range(n),k):
            free=[(i,j) for i,t in enumerate(P) for j in range(t+1,n) if j not in P]
            for es in product(range(p),repeat=len(free)):
                B=[[int(j==t) for j in range(n)] for t in P]
                for (i,j),e in zip(free,es):B[i][j]=e
                yield {tuple(sum(a*x[j] for a,x in zip(w,B))%p for j in range(n)) for w in product(range(p),repeat=k)}
def check(p,d):
    u,v,w=d;n=sum(d);h=Counter();zs=(0,)*w;ys=(0,)*v;xs=(0,)*u
    L=list(product(product(range(p),repeat=u),product(range(p),repeat=v),product(range(p),repeat=w)))
    H=[(x+tuple(-v%p for v in y)+zs,xs+y+tuple(-v%p for v in z),tuple(-v%p for v in x)+ys+z) for x,y,z in L]
    for D in subs(p,n):
        s=sum(x in D and y in D and z in D for x,y,z in H)
        assert s<=len(D)
        h[(len(D),s)]+=1
    return dict(p=p,dimensions=d,subgroups=sum(h.values()),counts=[(k,s,z) for (k,s),z in sorted(h.items())])
if __name__=='__main__':print(json.dumps([check(p,d) for p,d in [(2,(1,1,1)),(2,(2,1,1)),(2,(2,2,2)),(3,(1,1,1)),(3,(2,1,1)),(3,(2,2,1))]],indent=2))
