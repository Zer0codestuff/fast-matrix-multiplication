"""Reproducible modular Koszul and invertible-slice lower bounds over Q."""
from pathlib import Path
from random import Random
from math import comb
from time import perf_counter
from itertools import combinations
import json,sys
import numpy as np
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
from koszul_collision_packet_bounds import koszul,P
from obstruction_collision_packet_ranks import inv

def run():
 p=Path(__file__).resolve().parent;T=np.zeros((21,21,21),dtype=np.int64)
 for w,*E in abstract():T+=int(w)*np.einsum('i,j,k->ijk',*map(np.array,E))
 N=21;R=[];rng=Random(139871);t0=perf_counter();path=p/'E36-odd-universal-edge-defect-rank-lowers.json'
 for k in range(1,7):
    n=2*k+1;r=comb(n-1,k);best=0
    for rep in range(8 if k<5 else 1):
        W=np.array([[rng.randrange(P) for _ in range(N)] for __ in range(n)],dtype=np.int64);S=(W@T.reshape(N,-1)%P).reshape(n,N,N)
        X=koszul(S,k);a=nmod_mat(X.tolist(),P).rank();L=(a+r-1)//r
        if a>best:
            best=a;R.append(dict(n=n,p=k,matrix_rank=a,rank_one_bound=r,lower=L,projection=W.tolist()))
            path.write_text(json.dumps(dict(prime=P,trials=R),indent=2)+'\n')
            print('n',n,'p',k,'shape',X.shape,'rank',a,'rank1',r,'lower',L,'seconds',round(perf_counter()-t0,1),flush=True)
        if L>=36:break
    if L>=36 or k>=int(sys.argv[1]):break
if __name__=='__main__':run()
