#!/usr/bin/env python3
"""Modular linear scout for the first-order error response between two tagged terms."""
from F875_GENERAL_NATIVE_INVERSE_SANDWICH_SCOUT import *
from itertools import product
from random import Random
B2=list(product(range(2),repeat=2))
T6=list(product(range(2),repeat=6)) # short a,b ; source bs, target at ; external be,ae

def entry(aa,p):
    return [int(x)%p for x in aa]

def run(h,p,ns):
    rng=Random(8783); c={}; qc={}
    # contraction variables, then first-order physical error.
    L=[]; index={tag:4+i for i,tag in enumerate(T6)}
    for l,k in B2:
        x=np.zeros(68,dtype=np.int64); x[2*l+k]=1
        for a,b in B2:x[index[a,b,l,k,b,a]]=-1
        L.append(x)
    for it in range(ns):
        Z=[[[rng.randrange(p) for _ in range(3)] for b in range(2)] for a in range(2)]
        K,n=native(Z); inv=inverse(K,p)
        if inv is None:continue
        WX=W(Z[0][0],1); WY=W(Z[h[0]][h[1]],1)
        def A(i,j):return inv[i*n:(i+1)*n,j*n:(j+1)*n]
        exprs=[(WX@A(be,ae)@WY).flatten() for be,ae in B2]
        for a,b,bs,at,be,ae in T6:
            exprs.append((-WX@A(be,at)@W(Z[a][b],1)@A(bs,ae)@WY).flatten())
        acc(c,np.array(exprs).T,p)
    for j in sorted(c,reverse=True):
        for k in c:
            if k<j:c[k]=(c[k]-c[k][j]*c[j])%p
    free=[j for j in range(68) if j not in c]
    for j in free:
        v=np.zeros(68,dtype=np.int64); v[j]=1
        for k in c:v[k]=-c[k][j]
        acc(qc,np.array([np.array(L)@v]),p)
    print(h,p,'eq rank',len(c),'response rank',len(qc),'base',[v.tolist() for _,v in sorted(qc.items())])
if __name__=='__main__':
    for p in (101,2,3,7):
        for h in B2:run(h,p,160)
