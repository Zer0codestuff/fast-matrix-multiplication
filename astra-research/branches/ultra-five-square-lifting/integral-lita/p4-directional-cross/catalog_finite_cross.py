#!/usr/bin/env python3
"""Finite catalog-price comparison of physical P4 macro routers."""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import json,subprocess,sys
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from correlated_macro_policy import prep
R=Path(__file__).resolve().parents[3]/'ultra-two-square'
lines=subprocess.check_output([sys.executable,'-B','integer_square_comparison.py'],cwd=R,text=True)
BANK={tuple(map(int,z.split()[:3])):int(z.split()[3])for z in lines.splitlines()}
def key(v):return tuple(sorted(v))
@lru_cache(None)
def rank(D):
    a,b,c=D
    r=min(a*b*c,BANK.get(D,a*b*c))
    for j in range(3):
        for k in range(1,D[j]//2+1):
            U=tuple(D[i]if i!=j else k for i in range(3));V=tuple(D[i]if i!=j else D[i]-k for i in range(3))
            r=min(r,rank(key(U))+rank(key(V)))
    for A in product(*(tuple(i for i in range(1,d+1)if d%i==0)for d in D)):
        if A==(1,1,1)or A==D:continue
        B=tuple(d//a for d,a in zip(D,A))
        r=min(r,rank(key(A))*rank(key(B)))
    return r
@lru_cache(None)
def lambda_rank(P,D):
    if not P:return rank(key(D))
    f=10**20
    axes=[(2,1,1),(1,2,1),(1,1,2)]
    def Q(j):
        A=axes[j]
        return tuple(a*b for a,b in zip(A,D))
    for j,q in enumerate(P):
        W=P[:j]+P[j+1:]
        U=lambda_rank(W,D)
        a=lambda_rank(W,Q(q))+2*U
        b,c=(i for i in range(3)if i!=q)
        z=lambda_rank(W,Q(b))+lambda_rank(W,Q(c))
        f=min(f,4*U,a,z)
    return f
def calc(h,k):
    for p in combinations_with_replacement(range(3),k):
        if p[0]!=0 or max(p)!=len(set(p))-1 or tuple(Counter(p).values())!=tuple(sorted(Counter(p).values(),reverse=True)):continue
        V,M,u,S,L=prep(p)
        w=[rank(key(tuple(h*x for x in l)))for l in L]
        ans=milp(w,integrality=np.ones(len(V)),bounds=Bounds(0,1),constraints=LinearConstraint(M,u,u),
                 options=dict(time_limit=3,mip_rel_gap=0))
        U=[i for i,x in enumerate(ans.x)if x>.5]if ans.x is not None else S
        assert np.all(M[:,list(U)].sum(axis=1).A[:,0]==u)
        e=sum(w[i]for i in U);lam=lambda_rank(p,(h,h,h))
        if e<lam:print(json.dumps(dict(k=k,centers=p,seed=h,lower_cost=e,laminar=lam,
                         gain=lam-e,shapes=list(Counter(L[i]for i in U).items()),boxes=[V[i]for i in U])),flush=True)
if __name__=="__main__":
    for h in range(2,9):
        for k in (2,3):calc(h,k)
