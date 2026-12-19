"""Exterior 3-form obstruction to 11-term cyclic algorithms for E36 residual."""
from collections import defaultdict
from itertools import product,combinations,permutations
from pathlib import Path
import json
from flint import fmpq_mat
from E55_shared_commutator_images import core
p=Path(__file__).resolve().parent
def wedge(a,b):
 W=defaultdict(int)
 for I,x in a.items():
    for J,y in b.items():
       if set(I)&set(J):continue
       z=sum(i>j for i in I for j in J);W[tuple(sorted(I+J))]+=(-1)**z*x*y
 return {k:v for k,v in W.items()if v}
def add(*Q):
 D=defaultdict(int)
 for V in Q:
    for m,c in V.items():D[m]+=c
 return {m:c for m,c in D.items()if c}
def B(A):
 n=7
 def iX(i):
    return {tuple(j for j in K if j!=i):c*(-1)**K.index(i)for K,c in A.items()if i in K}
 return [[wedge(wedge(iX(i),iX(j)),A).get(tuple(range(7)),0)for j in range(n)]for i in range(n)]
def run():
 N=core();W={}
 for I in combinations(range(7),3):
    W[I]=sum((-1)**sum(u[i]>u[j] for i,j in combinations(range(3),2))*N[u[0]][u[1]][u[2]]for u in permutations(I))
 Z=B(W)
 e=lambda i:{(i,):1}
 alt=add({(0,1,2):1,(3,4,5):1},wedge(wedge(add(e(0),e(3)),add(e(1),e(4))),e(6)))
 A=B(alt);rd=fmpq_mat(Z).rank();rg=fmpq_mat(A).rank()
 D=dict(residual_form=[[K,v]for K,v in W.items()if v],residual_B=Z,residual_rank=rd,generic_triple_normal_form_B=A,rank_three_wedges_max=rg,residual_det=str(fmpq_mat(Z).det()))
 (p/'E63-E36-cyclic-wedge-invariant.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
if __name__=='__main__':run()
