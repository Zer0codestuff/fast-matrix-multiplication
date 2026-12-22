#!/usr/bin/env python3
"""Exact incidence, word lower bound, and finite physical regrouping fixture."""
from fractions import Fraction as F
import itertools,json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def mul(x,y):
    z=(x if y&1 else 0)^((x<<1) if y&2 else 0)
    return z^7 if z&4 else z


def projective(d):
    rows=[v for v in itertools.product(range(4),repeat=d) if any(v) and next(a for a in v if a)==1]
    P=np.asarray(rows,dtype=np.int16)
    table=np.asarray([[mul(x,y) for y in range(4)] for x in range(4)],dtype=np.int16)
    D=table[P[:,None,:],P[None,:,:]]
    A=(np.bitwise_xor.reduce(D,axis=2)==0).astype(np.int64)
    n=(4**d-1)//3;k=(4**(d-1)-1)//3;ell=(4**(d-2)-1)//3
    assert A.shape==(n,n) and np.all(A.sum(axis=0)==k) and np.all(A.sum(axis=1)==k)
    assert np.array_equal(A@A.T,ell*np.ones((n,n),dtype=np.int64)+(k-ell)*np.eye(n,dtype=np.int64))
    if d<=4:
        s=np.linalg.svd((A.astype(float)-k/n)/np.sqrt(n),compute_uv=False)
        assert np.allclose(s[:-1],np.sqrt((k-ell)/n)) and s[-1]<1e-12
    return A,dict(d=d,n=n,k=k,ell=ell,exact_diag=k-ell,normalized=np.sqrt((k-ell)/n))


def reduce(A,p):
    while A.shape[-1]>1:A=rn_store(A[...,::2]+A[...,1::2],p)
    return np.squeeze(A,axis=-1)


def physical(H,w,seed):
    I,_=projective(2)
    n=len(I);p=H.bit_length()
    rng=np.random.default_rng(seed)
    X=rng.integers(H,2*H,(n,w),dtype=np.int64)
    Y=rng.integers(H,2*H,(n,w),dtype=np.int64)
    Kb=np.empty((n,n));Kg=np.empty((n,n));G=np.empty((n,n))
    center=9*H/8
    for i in range(n):
        for j in range(n):
            W=X[i]*Y[j]
            G[i,j]=int(W.sum())/(2*w*H)-center
            R=rn_store(W,p)
            b=reduce(R,p)
            t=3*w//4
            S=R[:t].reshape((-1,3))
            L=rn_store(rn_store(S[:,0]+S[:,1],p)+S[:,2],p)
            rv=reduce(L,p)+reduce(R[t:],p)
            q=int(rn_store(np.array([rv],dtype=np.int64),p)[0])
            Kb[i,j]=int(b)/(2*w*H)-center
            Kg[i,j]=q/(2*w*H)-center
    E=np.where(I,Kb,Kg)-G
    sv=np.linalg.svd(E/np.sqrt(n),compute_uv=False)
    A=I-.25-1/(8*H)
    assert np.allclose(E-A,np.where(I,Kb,Kg)-(I-1)-(G+.75-1/(8*H)))
    return dict(n=n,w=w,H=H,unique_balanced=np.unique(Kb,return_counts=True)[0].tolist(),
                balanced_matches=int(np.count_nonzero(Kb==0)),
                regrouped_matches=int(np.count_nonzero(Kg==-1)),
                complete_case_products=n*n*w,masked_singular_values=sv.tolist(),
                ideal_mask_singular_values=np.linalg.svd(A/np.sqrt(n),compute_uv=False).tolist())


if __name__=="__main__":
    data=dict(incidence=[projective(d)[1] for d in [2,3,4,5]],
              physical=[physical(32,1<<18,4902),physical(32,1<<20,9353)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+chr(10))
    print(json.dumps(data,indent=2))
