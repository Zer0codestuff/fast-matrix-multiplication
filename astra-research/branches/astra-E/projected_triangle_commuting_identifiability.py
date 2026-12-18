"""Test minimal commuting dilation recovery from commutator image intersections."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from pathlib import Path
from time import perf_counter
import numpy as np
import json
from verify_abstract_triangle_packet_ranks import abstract
from koszul_collision_packet_bounds import local_tensor,P
from obstruction_collision_packet_ranks import inv,basis
from commuting_extension_scout import intersect,im
from merge_weighted_pairs_exact import norm
HERE=Path(__file__).resolve().parent

def run():
    data=[];rng=Random(625875);t0=perf_counter();T0=abstract(3);edges=[tuple(sorted((u,v))) for b,(u,v) in __import__('itertools').product(range(4),__import__('itertools').permutations(range(3),2))];K=sorted(set(edges))
    for Q in __import__('itertools').permutations(K):
        T=[]
        for w,V in T0:
            A=[tuple((i,c) for i,c in U if edges[i]!=Q[j]) for j,U in enumerate(V)]
            if all(A):T.append((w,A))
        U=local_tensor(T);n=U.shape[0];assert U.shape==(12,12,12);m=4
        distinct=[len({norm(V[j])[0] for _,V in T}) for j in range(3)]
        for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
            V=U.transpose(a,b,c);data0=[]
            for rep in range(2):
                while True:
                    W=np.array([[rng.randrange(11) for _ in range(n)] for _ in range(n)],dtype=np.int64)
                    if len(basis(W))==n:
                        Z=(W@V.reshape(n,-1)%P).reshape(n,n,n);A=inv(Z[0])
                        if A is not None:break
                X=Z[1:]@A%P;d0=len(X);H={i:[] for i in range(d0)};G={i:[] for i in range(d0)};rr=[]
                for i,j in combinations(range(d0),2):
                    C=(X[i]@X[j]-X[j]@X[i])%P;B=im(C);D=im(C.T)
                    rr.append(B.shape[1])
                    if B.shape[1]==2*m:
                        for k in (i,j):H[k].append(B);G[k].append(D)
                def meet(S):
                    if not S:return 0
                    A=S[0]
                    for B in S[1:]:A=intersect(A,B)
                    return A.shape[1]
                row=dict(generic_projection=W.tolist(),max_comm_rank=max(rr),commutator_rank_counts={k:rr.count(k) for k in set(rr)},
                         column_meets=[meet(H[i]) for i in range(d0)],row_meets=[meet(G[i]) for i in range(d0)])
                data0.append(row)
                print(Q,'axis',a,'unique_first_forms',distinct[a],'max_comm',max(rr),'meets',row['column_meets'],row['row_meets'],flush=True)
            data.append(dict(omitted=Q,axis=a,distinct_original_first_forms=distinct[a],stats=data0))
    (HERE/'abstract-triangle-projective-identifiability.json').write_text(json.dumps(data,indent=2));print('secs',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
