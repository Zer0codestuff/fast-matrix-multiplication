#!/usr/bin/env python3
from itertools import combinations, product
from random import Random
import json


def rank1(T,p):
    return all((T[3*i+k]*T[3*j+l]-T[3*i+l]*T[3*j+k])%p==0
               for i,j in combinations(range(3),2)
               for k,l in combinations(range(3),2))


def verify(B,p):
    if not any(B):return 0
    tr=(B[0]+B[4]+B[8])%p
    sq=[sum(B[3*i+k]*B[3*k+j]for k in range(3))%p
        for i,j in product(range(3),repeat=2)]
    Q=[(sq[k]-tr*v-(sq[0] if k%4==0 else 0))%p for k,v in enumerate(B)]
    yes=all((B[i]*Q[j]-B[j]*Q[i])%p==0 for i,j in combinations(range(9),2))
    hits=[d for d in range(p) if rank1([(v+(d if j%4==0 else 0))%p for j,v in enumerate(B)],p)]
    assert len(hits)==int(yes)
    if yes:
        k=next(i for i,v in enumerate(B)if v)
        assert Q[k]*pow(B[k],-1,p)%p==hits[0]
    return int(yes)


rng=Random(170180)
out=[]
for p in (2,3,5,7,11,101):
    base=product(range(p),repeat=8) if p<=3 else (
        tuple(rng.randrange(p) for _ in range(8)) for _ in range(1701))
    n=t=0
    for b in base:
        n+=1;t+=verify((0,)+b,p)
    out.append(dict(p=p,cases=n,nonzero_hits=t))
print(json.dumps(out,sort_keys=True,indent=2))
