"""Find a robust rank lower bound for a triangle modulo arbitrary same-edge tensors."""
from fractions import Fraction as F
from itertools import product,permutations
from random import Random
from math import comb
from time import perf_counter
from pathlib import Path
import json
import numpy as np
from flint import nmod_mat
from verify_abstract_triangle_packet_ranks import abstract
from koszul_collision_packet_bounds import koszul,local_tensor,P
from obstruction_collision_packet_ranks import inv,basis
HERE=Path(__file__).resolve().parent

def run():
    T=abstract(3);edges=[tuple(sorted((u,v))) for b,(u,v) in product(range(4),permutations(range(3),2))]
    X=sorted(set(edges));rng=Random(625875);out=[];t0=perf_counter();global_best=0
    for Q in permutations(X):
        W=[]
        for w,V in T:
            A=[tuple((i,c) for i,c in U if edges[i]!=Q[j]) for j,U in enumerate(V)]
            if all(A):W.append((w,A))
        U=local_tensor(W);dims=U.shape;best=max(dims);details=[]
        for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
            V=U.transpose(a,b,c);r,q,s=V.shape;n=min(q,s)
            for u in range(40):
                X0=np.array([[rng.randrange(11) for _ in range(r)] for j in range(3)],dtype=np.int64)
                Z=(X0@V[:,:n,:n].reshape(r,-1)%P).reshape(3,n,n);A=inv(Z[0])
                if A is None:continue
                Y,H=Z[1]@A%P,Z[2]@A%P;d=len(basis((Y@H-H@Y)%P));b0=n+(d+1)//2
                if b0>best:best=b0;details.append(dict(kind='commutator',axes=(a,b,c),d=d,projection=X0.tolist(),bound=b0))
            for k in range(3,min(9,r)+1):
                for p in range(1,k-1):
                    d=comb(k-1,p);x=comb(k,p)*q;y=comb(k,p+1)*s
                    if x*y>3000000 or (min(x,y)+d-1)//d<=best:continue
                    Z0=np.array([[rng.randrange(11) for _ in range(r)] for j in range(k)],dtype=np.int64) if k<r else np.eye(r,dtype=np.int64)
                    T0=(Z0@V.reshape(r,-1)%P).reshape(k,q,s)
                    Z=koszul(T0,p);h=nmod_mat(Z.tolist(),P).rank();bb=(h+d-1)//d
                    if bb>best:best=bb;details.append(dict(kind='koszul',axes=(a,b,c),dims=Z.shape,rank=h,rank_one_bound=d,wedge=p,projection=Z0.tolist(),bound=bb))
        global_best=max(global_best,best)
        q=dict(omitted_edge_by_axis=Q,mode_dims=dims,rank_lower=best,checks=details);out.append(q);print(q,flush=True)
    (HERE/'abstract-triangle-robust-same-edge-correction.json').write_text(json.dumps(dict(highest=global_best,seconds=round(perf_counter()-t0,1),proofs=out),indent=2))
if __name__=='__main__':run()
