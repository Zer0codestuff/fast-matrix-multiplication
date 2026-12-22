#!/usr/bin/env python3
"""Exact rank of the fixed-W first-order equations at public DPS48."""
from itertools import product
from pathlib import Path
from math import lcm, gcd, isqrt
from fractions import Fraction
import hashlib,json
import numpy as np
from flint import nmod_mat
from verify_D823_DPS48_stochastic_rounding_variance import load

def ints(t):
    m=lcm(*(x.denominator for v in t for x in v))
    return np.array([[int(m*x) for x in v]for v in t],dtype=np.int64),m

def rec(r,M):
    if not r:return Fraction(0)
    B=isqrt(M//2);x,y=M,r;u,v=0,1
    while y>B:
        q=x//y;x,y=y,x-q*y;u,v=v,u-q*v
    if not v or abs(v)>B or gcd(y,v)!=1 or (y-r*v)%M:
        return None
    return Fraction(y,v)
def main():
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    # Tensor coordinates order (A vector, B vector, C cyclic vector).
    J=np.zeros((48,32,16,16,16),dtype=np.int16)
    for t in range(48):
        for j in range(16):
            J[t,j,j,:,:]=np.outer(V[t],W[t])
            J[t,16+j,:,j,:]=np.outer(U[t],W[t])
    jac=J.reshape(1536,4096)
    # Exact tangent generators. All scales on the input legs are global,
    # hence these do not change the gauge dimensions.
    U=U.reshape(48,4,4);V=V.reshape(48,4,4)
    generators=[]
    for i,j in product(range(4),repeat=2):
        E=np.zeros((4,4),dtype=np.int64);E[i,j]=1
        g=np.column_stack(((U@E).reshape(48,16),(-E@V).reshape(48,16))).reshape(-1)
        generators.append(g)
    for i in range(48):
        g=np.zeros((48,32),dtype=np.int64)
        g[i,:16]=U[i].reshape(-1);g[i,16:]=-V[i].reshape(-1);generators.append(g.reshape(-1))
    G=np.stack(generators)
    assert np.count_nonzero(G@jac.astype(np.int64))==0
    p=1009
    Gg,gr=nmod_mat(64,1536,G.flatten().tolist(),p).rref()
    gauge_pivots=[]
    for i in range(gr):
        gauge_pivots.append(next(j for j in range(1536) if Gg[i,j]))
    free=[j for j in range(1536) if j not in set(gauge_pivots)]
    Jc=jac[free].T.astype(np.int64)
    jc=Jc.flatten().tolist()
    ranks=[];ans=None;M=1;Z=None;pivot=None
    for p0 in (1009,1013,1019,1021):
        A=nmod_mat(4096,len(free),jc,p0)
        NS,nn=A.nullspace()
        ranks.append([p0,len(free)-nn])
        if nn==0:break
        assert nn==1
        z=[int(NS[i,0])for i in range(len(free))]
        if pivot is None: pivot=next(i for i,t in enumerate(z)if t)
        inv=pow(z[pivot],-1,p0);z=[v*inv%p0 for v in z]
        if Z is None:Z=z
        else:
            c=pow(M,-1,p0)
            Z=[x+M*((y-x)*c%p0)for x,y in zip(Z,z)]
        M*=p0
        rr=[rec(v,M)for v in Z]
        if None in rr:continue
        L=lcm(*(x.denominator for x in rr))
        v=np.array([int(x*L)for x in rr],dtype=np.int64)
        if np.count_nonzero(Jc@v)==0:
            ans=v;break
    jr=max(y for _,y in ranks);nn=len(free)-jr
    out=dict(tape_terms=48,fixed_output='W',primes=ranks,unknowns=1536,tensor_coefficients=4096,
             exact_gauge_zero_DBrent=True,gauge_rank_mod_1009=gr,jacobian_rank_modular_lb=jr,
             excess_tangent_dimension_upper=nn)
    if ans is not None:
        q=np.zeros(1536,dtype=np.int64);q[free]=ans
        uv=q.reshape(48,32)
        quad=np.einsum('ti,tj,tk->ijk',uv[:,:16],uv[:,16:],W).reshape(-1)
        out['short_exact_tangent_verified']=True
        out['tangent_nonzero_entries']=[[int(i),int(z)]for i,z in enumerate(q)if z]
        out['gauge_fix_pivots']=gauge_pivots
        out['quadratic_residual_nnz']=int(np.count_nonzero(quad))
        off=np.column_stack((Jc,quad))
        out['quadratic_residual_augmented_mod_rank']=nmod_mat(4096,len(free)+1,off.flatten().tolist(),p).rank()
        out['denominator_for_UVW_scales']=[du,dv,dw]
    d=json.dumps(out,indent=2)+'\n';Path('verify-D858-fixed-output-dps-tangent.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
