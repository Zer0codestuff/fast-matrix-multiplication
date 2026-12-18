"""Scout commutator ranks independent of arbitrary degree-zero slice corrections."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from time import perf_counter
import numpy as np
from edge_pair_abstract import TR
from obstruction_collision_packet_ranks import basis,inv,P
HERE=Path(__file__).resolve().parent

def null(A):
    B=np.copy(A)%P;piv=[];m,n=B.shape;r=0
    for j in range(n):
        U=np.flatnonzero(B[r:,j])
        if not len(U):continue
        i=r+int(U[0]);B[[r,i]]=B[[i,r]];B[r]=B[r]*pow(int(B[r,j]),-1,P)%P;u=B[:,j].copy();u[r]=0;B=(B-u[:,None]*B[r][None,:])%P
        piv.append(j);r+=1
        if r==m:break
    R=[]
    for j in sorted(set(range(n))-set(piv)):
        v=np.zeros(n,dtype=np.int64);v[j]=1
        for i,k in enumerate(piv):v[k]=-B[i,j]%P
        R.append(v)
    return np.array(R,dtype=np.int64).reshape(-1,n),piv

def run(N):
    T=np.zeros((13,13,13),dtype=np.int64)
    for X in TR:
        for i in range(3):T+=np.einsum('i,j,k->ijk',*(np.array(v) for v in X[i:]+X[:i]))
    Q=T[:7,:7,7:];R=T[:7,7:,:7];rng=Random(62584);best=0;t0=perf_counter();dims={};out=[]
    e=np.eye(7,dtype=np.int64)
    Z=[x for x in product((0,1),repeat=7) if any(x)]+[[rng.randrange(11) for _ in range(7)] for __ in range(N)]
    for x0 in Z:
        def combine(x,B):return (np.array(x,dtype=np.int64)@B.reshape(7,42)%P).reshape(B.shape[1:])
        Q0,R0=combine(x0,Q),combine(x0,R);a,k0=null(R0);b,l0=null(Q0.T)
        if len(a)!=1 or len(b)!=1:continue
        u=a[0];v=b[0];K=np.zeros((7,6),dtype=np.int64);K[k0]=inv(R0[:,k0]);J=np.zeros((6,7),dtype=np.int64);J[:,l0]=inv(Q0[l0])
        F0=np.array([D@u%P for D in R]);G0=np.array([v@D%P for D in Q]);H0,_=null(np.column_stack((F0,G0)).T);H1,_=null(F0.T);H2,_=null(G0.T)
        tag=tuple(map(len,(H0,H1,H2)));dims[tag]=dims.get(tag,0)+1
        for u1 in (H0,H1,H2,e):
            if len(u1)<3:continue
            for _ in range(16):
                x,y=(np.array([[rng.randrange(11) for i in u1] for j in range(2)])@u1)%P
                A,B=combine(x,R),combine(y,R);C,D=combine(x,Q),combine(y,Q)
                L0,_=null(np.vstack((A@u%P,B@u%P)));M0,_=null(np.vstack((v@C%P,v@D%P)))
                F= (L0@((A@K%P@B-B@K%P@A)%P))%P
                G=(((C@J%P@D-D@J%P@C)%P)@M0.T)%P
                p,q=len(basis(F)),len(basis(G));h=p+q
                if h>best:
                    best=h;obj=dict(bound=h,p=p,q=q,x0=x0,x=x.tolist(),y=y.tolist(),prime=P)
                    out.append(obj);print(obj,'sec',round(perf_counter()-t0,1),flush=True)
    print('max bound',best,'kernel dims',dims,'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/'abstract-edge-pair-robust-commutator-scout.json').write_text(__import__('json').dumps(dict(best=best,certificates=out,common_normal_slice_kernel_dim=[(k,v) for k,v in sorted(dims.items())]),indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
