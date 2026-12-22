#!/usr/bin/env python3
"""Exact conditional parity and finite dense shared/independent tie noise."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def parity_tables():
    checks=0
    for M,sgn,p,q in product((8,16,32,64),(-1,1),(0,1),(0,1)):
        joint=Counter()
        for a,b in product(range(p,M,2),range(q,M,2)):
            base,r=divmod(a+b,2)
            v=base+int(r and sgn>0)
            joint[(v%(M//2),2*v-a-b)]+=1
            checks+=1
        assert {k[1] for k in joint}==({0} if p==q else {sgn})
        assert len(joint)==M//2 and len(set(joint.values()))==1
    return checks


def exact_tree(signs):
    P=Counter({(0,0):5,(0,1):3})
    for k,s in enumerate(signs,start=1):
        Q=Counter()
        for (u,p),a in P.items():
            for (v,q),b in P.items():
                z=u+v+(s*(1<<k) if p!=q else 0)
                Q[(z,0)]+=a*b
                Q[(z,1)]+=a*b
        P=Q
    den=sum(P.values())
    scale=1<<(len(signs)+1)
    E=F(sum(z*a for (z,p),a in P.items()),den*scale)
    var=F(sum(z*z*a for (z,p),a in P.items()),den*scale*scale)-E*E
    assert E==signs[0]*F(15,64)+sum(signs[1:])*F(1,4)
    assert var<F(1,2)
    return var


def dense():
    n,w,b,p=16,512,16,16
    H=1<<(p-1)
    K=(w//b).bit_length()-1
    rng=np.random.default_rng(41359748)
    res=[]
    for rep in range(64):
        A=rng.integers(H,2*H,(n,1,w),dtype=np.int64)
        B=rng.integers(H,2*H,(1,n,w),dtype=np.int64)
        W=A*B
        truth=W.sum(axis=-1)
        S=rn_store(W,p)
        for k in range(b.bit_length()-1): S=rn_store(S[...,::2]+S[...,1::2],p)
        U=S.copy()
        coeff=0
        for k in range(K):
            P=S[...,::2]+S[...,1::2]
            Q=U[...,::2]+U[...,1::2]
            G=np.left_shift(np.ones_like(P),np.maximum(0,np.frexp(P.astype(np.float64))[1]-p))
            G0=np.left_shift(np.ones_like(Q),np.maximum(0,np.frexp(Q.astype(np.float64))[1]-p))
            s=int(rng.integers(0,2))
            coeff+=(2*s-1)/4
            q,r=P//G,P%G
            q0,r0=Q//G0,Q%G0
            S=(q+((2*r>G)|((2*r==G)&(s==1))))*G
            U=(q0+((2*r0>G0)|((2*r0==G0)&(rng.integers(0,2,Q.shape)==1))))*G0
        E=(S[...,0]-truth)/(2*H*w)
        E0=(U[...,0]-truth)/(2*H*w)
        res.append((coeff,float(E.mean()),float(E0.mean()),
                    float(np.linalg.norm(E-coeff)/n),
                    float(np.linalg.norm(E,ord=2)/n),float(np.linalg.norm(E0,ord=2)/n)))
    x=np.array(res)
    return dict(n=n,w=w,b=b,p=p,upper_levels=K,replicates=len(res),products=len(res)*n*n*w,
                common_drift_correlation=float(np.corrcoef(x[:,0],x[:,1])[0,1]),
                common_matrix_mean_std=float(np.std(x[:,1])),
                independent_matrix_mean_std=float(np.std(x[:,2])),
                common_centered_residual_frobenius_per_n=float(np.mean(x[:,3])),
                common_norm_per_n=float(np.mean(x[:,4])),independent_norm_per_n=float(np.mean(x[:,5])))


if __name__=='__main__':
    V=[exact_tree(s) for s in product((-1,1),repeat=6)]
    report=dict(exact_parity_transitions=parity_tables(),exact_fixed_coin_trees=len(V),
                exact_max_var=str(max(V)),diagnostic=dense())
    s=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('DENSE-PAIRWISE-SHARED-TIE-COIN-CREATES-COHERENT-NOISE-REPLAY.json').write_text(s)
    print(s,end='')
