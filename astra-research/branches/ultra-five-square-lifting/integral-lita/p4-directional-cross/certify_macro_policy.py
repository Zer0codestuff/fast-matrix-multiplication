#!/usr/bin/env python3
"""Exact, solver-independent check of any proposed correlated macro policy."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
import hashlib,json,sys
from itertools import product
from math import prod,factorial
from pathlib import Path
from certify_square_cross import U,E0,E1,E2,volume
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from lita_fork_drift import mul,sub,pow_bounds,I

def path(q):
    p=[0]*3
    x=[tuple(p)]
    ends=[i for i in range(3)if i!=q]
    for j in (ends[0],q,ends[1]):
        p[j]=1;x.append(tuple(p))
    return x
def word(W):
    a=0
    for b in W:a=2*a+b
    return a
def all_words(T):
    L=[path(q)for q in T if q<3]
    X={tuple(word(x)for x in zip(*A))for A in product(*L)}
    if not L:return {(0,0,0)}
    return X
def shape_product(*w):
    return tuple(map(prod,zip(*w)))
def baseline(r,c,k):
    A=Counter({U:r-12*c,E0:2*c,E1:2*c,E2:2*c})
    B=Counter()
    for Z in product(A,repeat=k):
        B[shape_product(*Z)]+=prod(A[v]for v in Z)
    assert sum(prod(V)*j for V,j in B.items())==r**k
    return B
def save(p):
    O=json.loads(p.read_bytes());s,r,c,k=(O[h]for h in ('s','r','c','k'))
    e=Q(O['e']);t=e/3;eta=1-t;alpha=(e-1)/2;beta=e-2
    assert 2<e<3 and k>=2
    r0=r-12*c-O['tail'];assert r0>=0
    A=baseline(r,c,k);B=A.copy();done=set();boxes=0
    for T,W in O['replacements']:
        Z=tuple(T);assert len(T)==k and tuple(sorted(T))==Z and Z not in done
        assert all(q in range(4)for q in T);done.add(Z)
        maxn=prod(c if q<3 else r0 for q in T)*factorial(k)//prod(factorial(f)for f in Counter(T).values())
        assert sum(a for a,R in W)<=maxn
        typ=[((E0,E1,E2)[(q+1)%3],(E0,E1,E2)[(q+2)%3])if q<3 else (U,)for q in T]
        N=Counter(shape_product(*V)for V in product(*typ))
        X=all_words(T)
        for a,R in W:
            assert isinstance(a,int) and a>0
            Y=[]
            for V in R:
                assert len(V)==3 and all(B0 and len(set(B0))==len(B0)for B0 in V)
                Y.extend(product(*V))
                V0=tuple(map(len,V))
                assert max(V0)<=2**k
                B[V0]+=a;boxes+=1
            assert len(Y)==len(set(Y)) and set(Y)==X
            for V,v in N.items():B[V]-=v*a
    assert all(v>=0 for v in B.values()) and sum(prod(V)*j for V,j in B.items())==r**k
    s0=pow_bounds(s,I(e));target=I(1)
    for _ in range(k):target=mul(target,s0)
    H=[(A,(t,t,t)),(B,(t,t,t)),(B,(beta,1,1)),(B,(alpha,1,alpha)),(B,(alpha,alpha,1))]
    F=[sub(volume(W,G),target)for W,G in H]
    assert all(v[1]<0 for v in F),F
    return dict(s=s,r=r,c=c,k=k,tail=O['tail'],e=str(e),sha=hashlib.sha256(p.read_bytes()).hexdigest(),
        boxes=boxes,atlas_shapes=len(done),fixed_pressure_differences=[list(map(str,v))for v in F])

if __name__=="__main__":
    a=ArgumentParser();a.add_argument("files",type=Path,nargs="+");p=a.parse_args()
    for f in p.files:print(json.dumps(save(f),sort_keys=True),flush=True)
