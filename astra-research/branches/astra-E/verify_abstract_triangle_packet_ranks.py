"""Reproduce the bulk triangle and tetrahedron lower bounds from the raw y model."""
from itertools import permutations,combinations,product
from math import comb
from fractions import Fraction as F
from random import Random
from pathlib import Path
import json
import numpy as np
from flint import nmod_mat
from koszul_collision_packet_bounds import koszul,local_tensor,P
from obstruction_collision_packet_ranks import witness,basis,inv
HERE=Path(__file__).resolve().parent

def abstract(k):
    Y={x:i for i,x in enumerate((b,u,v) for b in range(4) for u,v in permutations(range(k),2))}
    out=[]
    for tr in combinations(range(k),3):
        for i,j,k0 in permutations(tr):
            for b in (0,3):
                if i<j<k0 or i>j>k0:
                    X=tuple(sorted((Y[b,u,v],1) for u,v in ((i,j),(j,k0),(k0,i))))
                    out.append((F(1 if b==0 else -1),(X,X,X)))
                a,c=(2,1) if b==0 else (1,2)
                D=[((a,j,k0,1),(c,k0,i,1),(b,i,j,-1)),
                    ((a,i,j,1),(c,j,k0,1),(b,k0,i,-1)),
                    ((a,k0,i,1),(c,i,j,1),(b,j,k0,-1))]
                out.append((F(1 if b==0 else -1),tuple(tuple(sorted((Y[h,u,v],r) for h,u,v,r in L)) for L in D)))
    return out

def run():
    T=abstract(3);assert len(T)==16
    Z=local_tensor(T);n=Z.shape[0];rng=Random(9678)
    for i in range(50):
        W=np.array([[rng.randrange(11) for k in range(n)] for j in range(3)],dtype=np.int64)
        H=(W@Z.reshape(n,-1)%P).reshape(3,n,n);I=inv(H[0])
        if I is None:continue
        X,Y=H[1]@I%P,H[2]@I%P;r=len(basis((X@Y-Y@X)%P))
        if n+(r+1)//2==16:break
    assert n+(r+1)//2==16
    A=dict(shape=Z.shape,nonsing_commutator_bound=16,commutator_rank=r,projection=W.tolist())
    Q=abstract(4);assert len(Q)==64
    U=local_tensor(Q);n=U.shape[0];rng=Random(9678)
    for i in range(4):
        W=np.array([[rng.randrange(11) for k in range(n)] for j in range(5)],dtype=np.int64)
        T0=(W@U.reshape(n,-1)%P).reshape(5,*U.shape[1:]);Z=koszul(T0,2);r=nmod_mat(Z.tolist(),P).rank()
        if r>378:break
    assert (r+5)//6==64
    B=dict(dim=U.shape,projection=W.tolist(),koszul_matrix_shape=Z.shape,rank=r,rank_one_bound=6,lower=64)
    (HERE/'abstract-triangle-tetrahedron-rank-certification.json').write_text(json.dumps(dict(triangle=A,tetrahedron=B),indent=2))
    print(A,'tetrahedron',B,flush=True)
if __name__=='__main__':run()
