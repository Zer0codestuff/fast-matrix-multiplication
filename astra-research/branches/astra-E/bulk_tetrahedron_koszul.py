"""Exact modular rank bounds on several overlapping ordinary-triple packets."""
from itertools import combinations, permutations
from math import comb
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json,sys
import numpy as np
from flint import nmod_mat
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from koszul_collision_packet_bounds import koszul,local_tensor,P
from obstruction_collision_packet_ranks import inv

HERE=Path(__file__).resolve().parent

def select(k):
    d=27;p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';R=trace_post_e20(d)
    ids={j for j,(u,v) in enumerate(R) if len(set(u[1]))==3 and set(u[1])<=set(range(5,5+k))};assert len(ids)==16*comb(k,3)
    with gzip.open(p,'rt') as s:
        load(s)
        return [read(L) for j,L in enumerate(s) if j in ids]

def run(k,opts):
    T=local_tensor(select(k));rng=Random(9678);t0=perf_counter();data=[];n=T.shape[0]
    for j in range(10):
        W=np.array([[rng.randrange(11) for i in range(n)] for k in range(3)],dtype=np.int64)
        A=(W@T.reshape(n,-1)%P).reshape((3,n,n));Q=inv(A[0])
        if Q is None:continue
        X,Y=A[1]@Q%P,A[2]@Q%P;B=(X@Y-Y@X)%P;z=nmod_mat(B.tolist(),P).rank()
        data.append(dict(method='commutator',matrix_rank=z,rank_lower=n+(z+1)//2,projection=W.tolist()))
        print('commutator',n,z,n+(z+1)//2,flush=True)
        if z==n:break
    for p,s in opts:
        r=2*p+1;D=comb(r-1,p)
        for t in range(s):
            W=np.array([[rng.randrange(11) for i in range(n)] for k in range(r)],dtype=np.int64)
            A=(W@T.reshape(n,-1)%P).reshape((r,n,n))
            B=koszul(A,p)
            before=perf_counter();z=nmod_mat(B.tolist(),P).rank()
            data.append(dict(method='projected Koszul',p=p,matrix_dim=B.shape,rank_one_bound=D,matrix_rank=z,rank_lower=(z+D-1)//D,projection=W.tolist()))
            print(p,B.shape,z,D,(z+D-1)//D,round(perf_counter()-before,2),flush=True)
            out=HERE/f'd27-bulk-{k}-vertices-projected-koszul.json';out.write_text(json.dumps(dict(vertices=k,terms=16*comb(k,3),shape=T.shape,data=data),indent=2))
    print('seconds',round(perf_counter()-t0,1),flush=True)

if __name__=='__main__':run(int(sys.argv[1]),[tuple(map(int,x.split(':'))) for x in sys.argv[2:]])
