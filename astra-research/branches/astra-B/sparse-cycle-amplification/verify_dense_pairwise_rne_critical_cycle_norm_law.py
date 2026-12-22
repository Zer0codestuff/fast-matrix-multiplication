#!/usr/bin/env python3
"""Exact cycle incidence checks, and exact-integer physical critical fixtures."""
from fractions import Fraction as F
import itertools,json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def cycle_checks():
    out=[]
    X=[[2,-1,0],[3,1,-1],[0,2,1]]
    G=[[sum(a*b for a,b in zip(u,v)) for v in X] for u in X]
    matmul=lambda U,V:[[sum(U[i][k]*V[k][j] for k in range(len(V))) for j in range(len(V))]
                        for i in range(len(U))]
    T=G
    for k in range(1,6):
        all_=simple=cnt=0
        for rows,cols in itertools.product(itertools.product(range(3),repeat=k),repeat=2):
            z=1
            for j in range(k):
                z*=X[rows[j]][cols[j]]*X[rows[(j+1)%k]][cols[j]]
            all_+=z
            if len(set(rows))==len(set(cols))==k:simple+=z;cnt+=1
        exact=sum(T[i][i] for i in range(3))
        assert exact==all_
        if k<=3:
            d=1
            for j in range(k):d*=3-j
            assert d*d==cnt
        else:assert cnt==0
        out.append(dict(k=k,trace=exact,all_words=3**(2*k),simple=simple,simple_count=cnt))
        T=matmul(T,G)
    return out


def physical(n,w,H,seed):
    rng=np.random.default_rng(seed)
    X=rng.integers(H,2*H,(n,w),dtype=np.int64)
    Y=rng.integers(H,2*H,(n,w),dtype=np.int64)
    A=np.empty((n,n))
    for k in range(0,n,2):
        W=X[k:k+2,None,:]*Y[None,:,:]
        T=W.sum(axis=-1)
        V=rn_store(W,H.bit_length())
        while V.shape[-1]>1:V=rn_store(V[...,::2]+V[...,1::2],H.bit_length())
        A[k:k+2]=(V[...,0]-T)/(2*w*H)
    B=A/n
    G=B@B.T
    z=np.linalg.svd(B,compute_uv=False)
    m2=float(np.sum(B*B));m4=float(np.sum(G*G));m6=float(np.trace(G@G@G))
    assert m4<=m2*m2+1e-12 and m6*m2+1e-12>=m4*m4
    assert abs(A.mean())<=z[0]+1e-12 and sqrt_or_zero(m6/m4)<=z[0]+1e-12
    return dict(n=n,w=w,H=H,lam=H/np.sqrt(w),stored_products=n*n*w,mean=float(A.mean()),
                top=z[:3].tolist(),upper4=m4**.25,lower6=sqrt_or_zero(m6/m4),
                trace2=m2,trace4=m4,trace6=m6)


def sqrt_or_zero(x):
    return float(np.sqrt(max(0,x)))


if __name__=="__main__":
    data=dict(cycles=cycle_checks(),
              physical=[physical(32,8192,H,83191+H) for H in [16,32,64,128]])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
