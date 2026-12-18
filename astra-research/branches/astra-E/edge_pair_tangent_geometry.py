"""Jacobian nullity and elementary-flip tangent directions of the abstract edge witness."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat
from pathlib import Path
import json
from edge_pair_abstract import abstract
from edge_pair_collision_beam import canonical
from obstruction_collision_packet_ranks import P
HERE=Path(__file__).resolve().parent

def run():
    T=canonical((w,*A) for w,A in abstract());n=13;r=len(T);N=3*n*r
    J=np.zeros((n**3,N),dtype=np.int64)
    def ix(i,j,k):return (3*i+j)*n+k
    for i,(w,*A) in enumerate(T):
        for j,k in product(range(3),range(n)):
            A0=A.copy();A0[j]=tuple(int(k==l) for l in range(n));d=w.numerator*pow(w.denominator,-1,P)%P
            J[:,ix(i,j,k)]=(d*np.einsum('u,v,w->uvw',*(np.array(t,dtype=np.int64) for t in A0))).ravel()%P
    H=nmod_mat(J.tolist(),P);rank=H.rank()
    G=[];labels=[]
    def v(moves):
        A=np.zeros(N,dtype=np.int64)
        for i,j,D,g in moves:
            for k,x in enumerate(D):A[ix(i,j,k)]=(g.numerator*pow(g.denominator,-1,P)*x)%P
        return A
    for i,(w,*A) in enumerate(T):
        for j in (0,1):G.append(v([(i,j,A[j],F(1)),(i,2,A[2],F(-1))]));labels.append(('gauge',i,j))
    for j in range(3):
        U=defaultdict(list);k,l=(j+1)%3,(j+2)%3
        for i,(w,*A) in enumerate(T):U[A[j]].append(i)
        for g in U.values():
            for a,b in combinations(g,2):
                for i,h in ((a,b),(b,a)):
                    x,y=T[i],T[h];G.append(v([(i,k,y[k+1],F(1)),(h,l,x[l+1],-x[0]/y[0])]))
                    labels.append(('flip',j,i,h))
    G=np.column_stack(G);assert not np.any(J@G%P);rr=nmod_mat(G.tolist(),P).rank()
    print('derivative',J.shape,'rank',rank,'kernel',N-rank,'known tangent',rr,'gauge/flip proposals',len(labels),flush=True)
    obj=dict(variables=N,Jacobian_shape=J.shape,rank_lower=rank,nullity_upper=N-rank,independent_gauge_and_flip_tangents=rr)
    if N-rank>rr:
        L,d=H.nullspace();assert d==N-rank
        X=np.array([L[i,j] for i,j in product(range(N),range(d))],dtype=np.int64).reshape(N,d)
        seen=G.copy();rank0=rr;new=[]
        for j in range(d):
            A=np.column_stack((seen,X[:,j]));h=nmod_mat(A.tolist(),P).rank()
            if h>rank0:seen=A;rank0=h;new.append(X[:,j].tolist())
        obj['extra_tangents_mod_prime']=new
    (HERE/'abstract-edge-pair-tangent-geometry.json').write_text(json.dumps(obj,indent=2))
if __name__=='__main__':run()
