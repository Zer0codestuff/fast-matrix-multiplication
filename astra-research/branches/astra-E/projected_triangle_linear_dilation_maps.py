"""Use linearity of the unknown off-diagonal dilation maps across all slices."""
from fractions import Fraction as F
from random import Random
from itertools import product,combinations,permutations
from pathlib import Path
from time import perf_counter
import numpy as np
from flint import nmod_mat
import json
from verify_abstract_triangle_packet_ranks import abstract
from koszul_collision_packet_bounds import local_tensor,P
from obstruction_collision_packet_ranks import inv,basis,fixed_basis
from commuting_extension_scout import intersect,im
from edge_pair_robust_commutators import null
HERE=Path(__file__).resolve().parent

def run(rep):
    data=[];rng=Random(625875);t0=perf_counter();T0=abstract(3);edges=[tuple(sorted((u,v))) for b,(u,v) in product(range(4),permutations(range(3),2))];K=sorted(set(edges))
    Q=tuple(K);T=[]
    for w,V in T0:
        A=[tuple((i,c) for i,c in U if edges[i]!=Q[j]) for j,U in enumerate(V)]
        if all(A):T.append((w,A))
    U=local_tensor(T);n=U.shape[0];assert U.shape==(12,12,12)
    C=fixed_basis(T,0)[0];m=4
    while True:
        W=np.array([[rng.randrange(11) for _ in range(n)] for _ in range(n)],dtype=np.int64)
        if len(basis(W))==n and np.all(W[0]@C%P):
            Z=(W@U.reshape(n,-1)%P).reshape(n,n,n);A=inv(Z[0])
            if A is not None:break
    X=Z[1:]@A%P;d0=len(X);H=[];G=[];rows=[]
    def mat(a):return (a@X.reshape(d0,-1)%P).reshape(n,n)
    for k in range(rep):
        z=np.array([rng.randrange(100) for _ in range(d0)],dtype=np.int64);A=mat(z);S,T1=None,None;chosen=[]
        for _ in range(12):
            q=np.array([rng.randrange(100) for _ in range(d0)],dtype=np.int64);B=mat(q);C0=(A@B-B@A)%P;F,G0=im(C0),im(C0.T)
            if F.shape[1]!=2*m:continue
            U0=F if S is None else intersect(S,F);V0=G0 if T1 is None else intersect(T1,G0)
            if S is None or U0.shape[1]<S.shape[1] or V0.shape[1]<T1.shape[1]:
                S,T1=U0,V0;chosen.append(q.tolist())
            if S.shape[1]==m and T1.shape[1]==m:break
        assert S is not None and T1 is not None
        P0,_=null(S.T);P1,_=null(T1.T)
        H.extend(np.multiply.outer(z,q).ravel()%P for q in P0);G.extend(np.multiply.outer(z,q).ravel()%P for q in P1)
        rows.append(dict(slice=z.tolist(),partners=chosen,dimensions=[S.shape[1],T1.shape[1]]))
    U0,_=null(np.array(H,dtype=np.int64));V0,_=null(np.array(G,dtype=np.int64))
    print('admissible linear map dimensions',len(U0),len(V0),'seconds',round(perf_counter()-t0,1),flush=True)
    # Solve the linear compatibility for unknown gluing matrix between the
    # potential column and row map spaces.
    U0=np.array([r.reshape(d0,n) for r in U0],dtype=np.int64).transpose(1,2,0)
    V0=np.array([r.reshape(d0,n) for r in V0],dtype=np.int64).transpose(1,0,2)
    u=U0.shape[-1];v=V0.shape[1];N=[]
    for i,j in combinations(range(d0),2):
        A=(np.multiply.outer(U0[j],V0[i]).transpose(0,3,1,2)-np.multiply.outer(U0[i],V0[j]).transpose(0,3,1,2)).reshape(n*n,u*v)%P
        r=(X[i]@X[j]-X[j]@X[i]).reshape(n*n,1)%P
        N.extend(np.column_stack((A,r)))
    M=np.array(N,dtype=np.int64)
    rank0=nmod_mat(M[:,:-1].tolist(),P).rank();rank1=nmod_mat(M.tolist(),P).rank()
    print('gluing variables',u*v,'rank',rank0,'augmented',rank1,flush=True)
    (HERE/'abstract-triangle-linear-dilation-maps.json').write_text(json.dumps(dict(omitted=Q,normalizer=W.tolist(),samples=rows,U_dims=u,V_dims=v,
        gluing_rank=rank0,gluing_augmented_rank=rank1,seconds=round(perf_counter()-t0,1)),indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
