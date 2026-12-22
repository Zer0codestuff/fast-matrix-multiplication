#!/usr/bin/env python3
"""Frobenius/Koszul rank lower for the exact 24-moving-slot packet."""
from itertools import combinations
from pathlib import Path
from math import comb
import hashlib,json,numpy as np
from flint import nmod_mat
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def rank(Z,p):
    return nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p).rank()
def pivot(Z,p):
    A,r=nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p).rref()
    return [next(j for j in range(Z.shape[1])if A[i,j])for i in range(r)]
def flatten(T,k,p):
    q,b,c=T.shape
    L=list(combinations(range(q),k));R={r:i for i,r in enumerate(combinations(range(q),k+1))}
    F=np.zeros((len(R)*c,len(L)*b),np.int64)
    for h,s in enumerate(L):
        for j in range(q):
            if j in s:continue
            u=tuple(sorted(s+(j,)))
            sign=(-1)**sum(x<j for x in s)
            i=R[u]
            F[i*c:(i+1)*c,h*b:(h+1)*b]+=sign*T[j,:,:].T
    return F
def main():
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    T=[ints(a)[0][K]for a in zip(*load())]
    p=1009;rng=np.random.default_rng(746864)
    B=[pivot(t,p)for t in T]
    out=[]
    for a in range(3):
        q0,b0,c0=[T[(a+j)%3][:,B[(a+j)%3]]for j in range(3)]
        for q in (3,5,7,9):
            pv=rng.integers(-2,3,(q0.shape[1],q),dtype=np.int64)
            assert rank(pv,p)==q
            U=q0@pv
            Q=np.einsum('is,it,iu->stu',U,b0,c0)
            F=flatten(Q,q//2,p)
            r=rank(F,p);cost=comb(q-1,q//2);lb=(r+cost-1)//cost
            d=dict(projected_axis='UVW'[a],projection=pv.tolist(),q=q,wedge_degree=q//2,
                   p=p,rank_mod_p=r,rank_per_rank_one_atom=cost,bound=lb)
            out.append(d);print({k:v for k,v in d.items()if k!='projection'},flush=True)
            if lb>=24: break
        if out[-1]['bound']>=24:break
    doc=dict(packet_24=K,coordinate_support_restriction=B,results=out,strongest_lower=max(o['bound']for o in out))
    d=json.dumps(doc,indent=2)+'\n';Path('verify-D864-DPS48-arc-packet-koszul.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),doc['strongest_lower'],flush=True)
if __name__=='__main__':main()
