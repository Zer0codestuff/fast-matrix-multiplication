"""Eight independent one-slice substitutions per mode; common annihilator certificate."""
from pathlib import Path
from random import Random
from math import comb
from collections import defaultdict
from itertools import product
import json
import numpy as np
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
from koszul_collision_packet_bounds import koszul,P
from obstruction_collision_packet_ranks import inv

def run():
 p=Path(__file__).resolve().parent;T=abstract();J={11,12,13,14,17,18,19,20};core=sorted(set(range(21))-J);F=(0,3,2,5);CI=(1,4,6,7,8,9,10);X=np.zeros((21,7),dtype=np.int64)
 for i,j in enumerate(CI):X[j,i]=1
 X[2,0]=X[5,1]=-1
 classified=[];used=set();S=np.zeros((7,7,7),dtype=np.int64)
 for i,(w,*E) in enumerate(T):
    z=[(j,k) for j,A in enumerate(E) for k in J if A[k]]
    if z:
        assert len(z)==1;axis,k=z[0];assert sum(map(bool,E[axis]))==1;assert (axis,k) not in used;used.add((axis,k));assert not any(np.array(E[(axis+1)%3])@X)
        classified.append((i,axis,k))
    u=list(map(lambda a:np.array(a)@X,E));S+=int(w)*np.einsum('i,j,k->ijk',*u)
 assert len(used)==24
 R=[];rng=Random(139871)
 for k in range(1,4):
    n=2*k+1;r=comb(n-1,k);best=0
    for rep in range(64 if k<3 else 1):
        W=np.array([[rng.randrange(P) for _ in range(7)] for __ in range(n)],dtype=np.int64) if n<7 else np.eye(7,dtype=np.int64);A=(W@S.reshape(7,-1)%P).reshape(n,7,7)
        Y=koszul(A,k);a=nmod_mat(Y.tolist(),P).rank();L=(a+r-1)//r
        if a>best:
            best=a;R.append(dict(n=n,p=k,matrix_rank=a,rank_one_bound=r,lower=L,projection=W.tolist()))
            print('n',n,'p',k,'shape',Y.shape,'rank',a,'rank1',r,'residual',L,'total',24+L,flush=True)
 (p/'E36-odd-universal-edge-defect-24subs-bound.json').write_text(json.dumps(dict(substituted_terms=classified,projector=X.tolist(),remaining_dims=[7]*3,prime=P,trials=R,overall_lower=24+max(x['lower'] for x in R)),indent=2)+'\n')
if __name__=='__main__':run()
