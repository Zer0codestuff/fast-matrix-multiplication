#!/usr/bin/env python3
"""Exact signed window and rectangle moments; finite rank-two diagnostics."""
from fractions import Fraction as F
import itertools,json
from math import sqrt
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_pure_pairwise_rne_supercrossover_parity_law import round_grid_int


def exact_rectangle():
    out=[]
    for d in [1,2,3,4]:
        ans=0
        for z in itertools.product([-1,1],repeat=4*d):
            ua,ub,va,vb=[z[i*d:(i+1)*d] for i in range(4)]
            terms=[sum(a*b for a,b in zip(u,v)) for u,v in [(ua,va),(ub,va),(ub,vb),(ua,vb)]]
            ans+=terms[0]*terms[1]*terms[2]*terms[3]
        q=F(ans,2**(4*d)*d**4)
        assert q==F(1,d**3)
        out.append(dict(lanes=d,enumerated=2**(4*d),moment=str(q)))
    return out


def erasure():
    count=0
    for H in [128,256,512]:
        for odd in [False,True]:
            N=9*H//8-int(odd)
            # Sum input in four-count units; normalization around the selected
            # word avoids representing noninteger shifted half counts.
            b=2*N
            for g,w0,w1 in [(1,H,2*H),(2,2*H,4*H)]:
                for word in range(w0,w1,g):
                    k=word-b
                    if k==0:continue
                    y=word
                    num=0
                    while y!=b:
                        u=y+b
                        G=(2 if u<4*H else 4)
                        # Parity differs only above the outer grow, but the
                        # requested check shifts all exact addition midpoints.
                        q,r=divmod(u,G)
                        q+=int(2*r>G or (2*r==G and (q%2==0 if odd else q%2==1)))
                        op=(q*G)//2
                        assert 3*abs(op-b)<=2*abs(y-b)
                        assert abs(y-b)>2 or op==b
                        y=op;num+=1
                        assert num<32
                    count+=1
    return dict(single_defect_seed_checks=count)


def diagnostic(n,w,H,seed):
    rng=np.random.default_rng(seed)
    p=H.bit_length()
    X=rng.integers(H,2*H,(n,w),dtype=np.int64)
    Y=rng.integers(H,2*H,(n,w),dtype=np.int64)
    a=(3*H-1)/(2*H)
    dx=X/H-a;dy=Y/H-a
    U=(H*a/(2*w))*dx.sum(axis=1)
    V=(H*a/(2*w))*dy.sum(axis=1)
    const=.75-1/(8*H)
    mod=const-U[:,None]-V[None,:]
    Z=np.zeros((n,n)); K=np.zeros((n,n));res=np.zeros((n,n))
    for k in range(0,n,2):
        B=X[k:k+2,None,:]*Y[None,:,:]
        T=B.sum(axis=-1)
        R=rn_store(B,p)
        while R.shape[-1]>1:R=rn_store(R[...,::2]+R[...,1::2],p)
        Z[k:k+2]=(R[...,0]-T)/(2*w*H)
        K[k:k+2]=R[...,0]/(2*w*H)-9*H/8
        res[k:k+2]=-(T/(2*w*H)-9*H/8)-mod[k:k+2]
    assert np.max(np.abs(Z-mod-res-K))<1e-11
    sv=lambda a:np.linalg.svd(a/n,compute_uv=False)
    A,B,C=map(sv,(Z,mod,res))
    lam=H/sqrt(w); pred1=(sqrt(9+3*lam*lam)+3)/8;pred2=(sqrt(9+3*lam*lam)-3)/8
    return dict(n=n,w=w,H=H,lambda_=lam, physical_products=n*n*w,phys=A[:3].tolist(),
             macro=B[:3].tolist(),exact_bulk_norm=float(C[0]),computed_defect_norm=float(sv(K)[0]),
             computed_defect_count=int(np.count_nonzero(K)),limit_macro=[pred1,pred2])


if __name__=="__main__":
    data=dict(rectangle=exact_rectangle(),erasure=erasure(),
              diagnostic=[diagnostic(24,16384,32,175),diagnostic(24,65536,32,2621)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
