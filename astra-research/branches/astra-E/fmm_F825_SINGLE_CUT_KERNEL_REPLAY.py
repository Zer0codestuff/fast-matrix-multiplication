#!/usr/bin/env python3
"""Literal projected wedge replay for the rank-one nonzero width-overlap kernel."""
from itertools import product,combinations
import numpy as np
from random import Random
from fmm_F816_masked5_first_order_pair_graph_scout import lsys,rank

def wedge(a,b,p):
    return np.array([(a[i]*b[j]-a[j]*b[i])%p for i,j in combinations(range(3),2)],dtype=np.int64)
def native(t,alpha,p):
    keep=[i for i in range(4)]
    v=next(i for i in range(4)if alpha[i]%p)
    keep.remove(v)
    proj=np.zeros((4,3),dtype=np.int64)
    proj[keep]=np.eye(3,dtype=np.int64)
    proj[v]= -np.array([alpha[i]for i in keep],dtype=np.int64)*pow(alpha[v],-1,p)%p
    K=np.zeros((6*t,6*t),dtype=np.int64)
    for i,j,k,h in product(range(2),range(2),range(t),range(3)):
        K[3*(t*j+k):3*(t*j+k)+3,3*(t*i+k)+h]=wedge(proj[2*i+j],np.eye(3,dtype=np.int64)[h],p)
    return K,proj
def run(p,cases,t):
    rng=Random(825);checked=0;fixtures=[]
    for case in range(cases):
        # Nonzero b row u0 and c row v0 share width0; remaining optional
        # physical slices occupy disjoint widths. Transport by random width shears.
        B=np.zeros((2,t),dtype=np.int64);C=np.zeros((2,t),dtype=np.int64)
        B[0,0]=C[0,0]=1
        if case%2:B[1,1]=1
        if case%3:C[1,2]=1
        for _ in range(4):
            i,j=rng.sample(range(t),2);z=rng.randrange(p)
            B[:,i]=(B[:,i]+z*B[:,j])%p
            C[:,j]=(C[:,j]-z*C[:,i])%p
        assert np.array_equal(B@C.T%p,[[1,0],[0,0]])
        cases_alpha=(product(range(p),repeat=4) if p<=3
                  else (tuple(rng.randrange(p) for _ in range(4))for h in range(11)))
        for alpha in cases_alpha:
            if (alpha[0]*alpha[3]-alpha[1]*alpha[2])%p==0:continue
            K,U=native(t,alpha,p)
            w=wedge(U[2],U[3],p)
            cw=(C.reshape(-1,1)@w[None,:]).reshape(-1,1)%p
            x,_,_=lsys(K,cw,p)
            assert np.any(w)
            assert not np.any(B.reshape(1,-1)@x.reshape(-1,3)%p)
            checked+=1
        K,U=native(t,(1,0,0,0),p)
        cw=(C.reshape(-1,1)@wedge(U[2],U[3],p)[None,:]).reshape(-1,1)%p
        v=np.zeros((6*t,1), dtype=np.int64)
        for k in range(t):v[3*(t+k):3*(t+k)+3,0]=(C[0,k]*U[3]-C[1,k]*U[2])%p
        assert np.array_equal(K@v%p,cw)
        fixtures.append(case)
    print(p,t,cases,checked,'PASS native inverses and regular lift at D')
for p in (2,3,101):run(p,9,3)
