#!/usr/bin/env python3
"""Pilot: recover deleted second-leaf class over fixed short factors by exact-span screens."""
from itertools import permutations, product, combinations
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1223_width8_paired_smirnov_polar_centers import load
from scout_C1228_smirnov_local_low_short_rank_packet_census import frames
from verify_C1200_trace_mask_border9_standalone import rank_mod

def trial(t0,t1,p):
    T=load();F=frames(T,t0,p);H=frames(T,t1,p)
    A=[np.array(e[1],dtype=np.int64).reshape(2,2) for e in F]
    C2=[np.array(e[2],dtype=np.int64) for e in H]
    P=[np.array([[1,0],[0,1]],dtype=np.int64),np.array([[0,1],[1,0]],dtype=np.int64)]
    S=[np.array([[1,0],[0,1]],dtype=np.int64),np.array([[1,0],[0,-1]],dtype=np.int64)]
    allR=[]
    for reverse, (i,j,k,l) in product((False,True),product(range(2),repeat=4)):
        B=[P[i]@S[k]@(np.array(e[1],dtype=np.int64).reshape(2,2).T if reverse else np.array(e[1],dtype=np.int64).reshape(2,2))@P[j]@S[l] for e in H]
        E=[np.outer(a.reshape(-1),c).reshape(-1)%p for a,c in zip(B,C2)]
        for d in range(13):
            U=np.array(E[:d]+E[d+1:],dtype=np.int64)
            if rank_mod(np.array(E,dtype=np.int64),p)<13:raise RuntimeError('dependent entire dyad set')
            R=[]
            for g,a in enumerate(A):
                C=np.kron(a.reshape(-1,1),np.eye(8,dtype=np.int64)).T
                M=np.concatenate([U,C],axis=0)%p
                r=rank_mod(M,p)
                r2=rank_mod(np.concatenate([M,E[d][None,:]],axis=0)%p,p)
                if r==r2:R.append(g+1)
            if len(R)>1:allR.append((reverse,(i,j,k,l),d+1,R))
    return allR

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--t0',type=int,default=3);A.add_argument('--t1',type=int,default=3);a=A.parse_args()
    X=trial(a.t0,a.t1,1009)
    print("multiple-short candidates",len(X),X[:40])
    Path('C-FMM-1240-SMIRNOV-TWO-BRIDGE-RECABLERS-MODULAR.json').write_text(json.dumps(dict(t0=a.t0,t1=a.t1,candidates=X),indent=2)+'\n')
