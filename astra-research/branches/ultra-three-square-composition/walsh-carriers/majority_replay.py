#!/usr/bin/env python3
"""Half-only width-three construction from pair and majority functions."""
from collections import Counter
from itertools import product
from math import comb
import json
from replay import masks, subs, parity


def majority_chart(M):
    r=2
    while comb(r+1,3)<M:r+=1
    H=masks(r,1); targets=(masks(r,2)+masks(r,3))[:M]
    D=H+targets
    idx={v:i for i,v in enumerate(D)}
    names={v:i for i,v in enumerate(targets)}
    F=[Counter() for v in D]
    for A in D:
        k=A.bit_count()
        moments={}
        if k==2:moments[names[A]]=2
        if k==3:
            moments[names[A]]=-1
            moments.update({names[a]:1 for a in subs(A) if a.bit_count()==2})
        for T in subs(A):
            if T not in idx:continue
            for i,v in moments.items():F[idx[T]][i]+=parity(A^T)*v
    F=[{i:v for i,v in x.items()if v}for x in F]
    # Check all (h,input h',output index pairs). Nonzero coefficients
    # only come from diagonal slots, by the rank-one tests below.
    for h,S in enumerate(targets):
        inds=[j for j in range(r)if S>>j&1]
        A=Counter()
        for T,row in zip(D,F):
            diag=[int(bool(T>>j&1))for j in inds]
            if len(diag)==2:diag.append(0)
            d=int(sum(diag)>=2)
            v=[d-z for z in diag]
            assert sum(bool(z)for z in v)<=1
            for k,c in enumerate(v):
                if not c:continue
                for j,a in row.items():A[j,k]+=c*a
        assert {k:v for k,v in A.items()if v}=={(h,j):2 for j in range(3)}
    return dict(M=M,r=r,L=len(D),positions=9*M*M,
                carrier_nonzero=sum(map(len,F)),max_abs=max(abs(v)for f in F for v in f.values()))


print(json.dumps([majority_chart(m)for m in (1,2,3,4,5,6,7,10,15,20,30,40,44,55,64,76,100,150,211,400,700,1000,1024)],sort_keys=True,indent=2))
