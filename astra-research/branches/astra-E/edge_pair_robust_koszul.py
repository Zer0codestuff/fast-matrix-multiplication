"""Off-diagonal Koszul lower bounds on any single-factor substituted edge pair."""
from itertools import product, permutations
from math import comb
from random import Random
from time import perf_counter
from pathlib import Path
import json
import numpy as np
from flint import nmod_mat
from edge_pair_abstract import TR
from koszul_collision_packet_bounds import koszul,P
HERE=Path(__file__).resolve().parent

def run():
    T=np.zeros((13,13,13),dtype=np.int64)
    for X in TR:
        for i in range(3):T+=np.einsum('i,j,k->ijk',*(np.array(v) for v in X[i:]+X[:i]))
    Q=T[:7,:7,7:];R=T[:7,7:,:7];rng=Random(62584);best=0;t0=perf_counter();out=[]
    for n in range(3,8):
        for p in range(1,n-1):
            D=comb(n-1,p)
            for k in range(6 if n<7 else 1):
                W=np.array([[rng.randrange(11) for _ in range(7)] for __ in range(n)],dtype=np.int64) if n<7 else np.eye(7,dtype=np.int64)
                F=(W@Q.reshape(7,42)%P).reshape(n,7,6);G=(W@R.reshape(7,42)%P).reshape(n,6,7)
                X,Y=koszul(F,p),koszul(G,p)
                a,b=(nmod_mat(A.tolist(),P).rank() for A in (X,Y));lo=(a+b+D-1)//D;best=max(lo,best)
                rec=dict(projected_dim=n,wedge=p,rank_one_bound=D,rank_Q=a,rank_R=b,forced_residual_lower=lo,projection=W.tolist())
                out.append(rec)
                print(n,p,a,b,D,lo,flush=True)
    obj=dict(after_six_slice_substitution=best,total_tensor_rank_lower=6+best,calculations=out)
    (HERE/'abstract-edge-pair-robust-koszul.json').write_text(json.dumps(obj,indent=2))
    print('best',best,'total',best+6,'seconds',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
