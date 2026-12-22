#!/usr/bin/env python3
"""Exact full tensor tangent, with all 3 output/input legs variable."""
from itertools import product
from pathlib import Path
from math import lcm
import numpy as np
from flint import nmod_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints,rec
from verify_D823_DPS48_stochastic_rounding_variance import load

def raw():
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    J=np.zeros((48,48,16,16,16),dtype=np.int16)
    for k in range(48):
        for j in range(16):
            J[k,j,j,:,:]=np.outer(V[k],W[k]);J[k,16+j,:,j,:]=np.outer(U[k],W[k]);J[k,32+j,:,:,j]=np.outer(U[k],V[k])
    return np.stack((U,V,W),axis=1),[du,dv,dw],J.reshape(2304,4096)
def gauge(T):
    A=T.reshape(48,3,4,4);G=[]
    for i in range(48):
        for k in (0,1):
            X=np.zeros_like(A);X[i,k]=A[i,k];X[i,2]=-A[i,2];G.append(X.reshape(-1))
    for k,i,j in product(range(3),range(4),range(4)):
        X=np.zeros_like(A);M=np.zeros((4,4),dtype=np.int64);M[i,j]=1
        X[:,k,:,:]=M@A[:,k,:,:]
        X[:,(k-1)%3,:,:]=-A[:,(k-1)%3,:,:]@M
        G.append(X.reshape(-1))
    return np.stack(G)
def mod(Z,p):
    return nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p)
def main():
    T,scale,J=raw();G=gauge(T);p0=1009
    assert not np.count_nonzero(G@J.astype(np.int64))
    E,r=mod(G%p0,p0).rref();assert r==141
    piv=[next(x for x in range(2304)if E[i,x])for i in range(r)]
    free=[j for j in range(2304) if j not in set(piv)]
    C=J[free].T.astype(np.int64)
    M=1;D=None;solved={};rt=None;ps=[]
    for p in (65521,65519,65497,65479,65449,65447):
        NS,n=mod(C%p,p).nullspace()
        print('prime',p,'restricted nullity',n,flush=True)
        assert n==10
        xs=np.array([[int(NS[i,j])for i in range(len(free))]for j in range(n)],dtype=np.int64)
        # Match the column basis by common first missing-pivot row detail; FLINT
        # returns a subspace basis with identity on the same free coordinates.
        used=[j for j in range(len(free))if sum(int(x)for x in xs[:,j])==1 and max(xs[:,j])==1]
        cand=[]
        for i in range(n):
            cand.append(max(j for j in used if xs[i,j]==1 and np.count_nonzero(xs[:,j])==1))
        if rt is None:rt=cand
        else:assert rt==cand
        if D is None:D=xs
        else:
            c=pow(M,-1,p)
            D=D+M*((xs-D)*c%p)
        M*=p;ps.append(p)
        for k in range(n):
            if k in solved:continue
            R=[rec(int(z),M)for z in D[k]]
            if None in R:continue
            s=lcm(*(x.denominator for x in R))
            v=[int(x*s)for x in R]
            if max(map(abs,v))*int(np.max(np.abs(C)))*len(free)>2**60:
                raise OverflowError('Exact reconstruction multiplication too wide')
            if np.any(C@np.array(v,np.int64)):continue
            z=np.zeros(2304,np.int64);z[free]=v
            solved[k]=[(int(j),int(v))for j,v in enumerate(z)if v]
        print('reconstructed exact tangent directions',len(solved),flush=True)
        if len(solved)==n:break
    assert len(solved)==10
    R=np.zeros((10,2304),np.int64)
    for i,C in solved.items():
        for j,v in C:R[i,j]=v
    rr=mod(R[:,free]%p0,p0).rank();assert rr==10
    stats=dict(variables=2304,equations=4096,common_leg_denominators=scale,
               gauge_count=141,all_exact_gauge_relations=True,
               gauge_pivot_coordinates=piv,tangent_dimension=151,essential_tangent=10,
               modular_reconstruction_primes=ps,tangent_basis=[solved[k]for k in range(10)])
    d=json.dumps(stats,indent=2)+'\n';Path('verify-D873-DPS48-full-tangent.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),r,rr,flush=True)
if __name__=='__main__':main()
