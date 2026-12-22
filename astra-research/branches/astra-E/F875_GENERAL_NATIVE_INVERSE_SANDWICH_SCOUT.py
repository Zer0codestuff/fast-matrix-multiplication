#!/usr/bin/env python3
"""Find the exact common native projected wedge sandwich annihilator for pairs of rank-one heads."""
from itertools import product,combinations
from random import Random
import sys
import numpy as np
from fmm_F852_pair_overlap_33_exact_certs import native
from fractions import Fraction

def W(u,k):
    n=len(u);small=list(combinations(range(n),k));big=list(combinations(range(n),k+1))
    idx={v:i for i,v in enumerate(big)}
    a=np.zeros((len(big),len(small)),dtype=np.int64)
    for t,I in enumerate(small):
        for z in range(n):
            if z not in I:
                a[idx[tuple(sorted(I+(z,)))],t]=u[z]*(-1 if sum(j<z for j in I)%2 else 1)
    return a

def inverse(M,p):
    a=np.array(M,dtype=np.int64); n=a.shape[0]
    a=np.concatenate((a%p,np.eye(n,dtype=np.int64)),axis=1)
    for j in range(n):
        nz=np.flatnonzero(a[j:,j])
        if not len(nz):return
        k=j+nz[0]
        if k!=j: a[[j,k]]=a[[k,j]]
        a[j]=(a[j]*pow(int(a[j,j]),-1,p))%p
        z=a[:,j].copy();z[j]=0
        a=(a-z[:,None]*a[j][None,:])%p
    return a[:,n:]

def acc(R,E,p):
    for x in E:
        x=x%p
        for i in sorted(R):
            if x[i]:x=(x-x[i]*R[i])%p
        z=np.flatnonzero(x)
        if len(z):
            j=int(z[0]);R[j]=(x*pow(int(x[j]),-1,p))%p

def run(s,p,runs=50):
    rng=Random(8750+s);q=2*s-1;k=s-1
    R={z:{} for z in product(range(2),repeat=2)}
    for run in range(runs):
        Z=[[[int(v==i+j) if run==0 else rng.randrange(p) for v in range(q)] for j in range(s)] for i in range(s)]
        K,L=native(Z); inv=inverse(K,p)
        if inv is None:continue
        L1=W(Z[0][0],k)
        for h,R0 in R.items():
            R1=W(Z[h[0]][h[1]],k)
            E=[]
            for j,i in product(range(s),repeat=2):
                block=inv[j*L:(j+1)*L,i*L:(i+1)*L]
                E.append(((L1@block@R1)%p).flatten())
            acc(R0,np.array(E).T,p)
    for h,R0 in R.items():
        for i in sorted(R0,reverse=True):
            for j in R0:
                if j<i:R0[j]=(R0[j]-R0[j][i]*R0[i])%p
        if s<=4:
            print(s,p,h,'rank',len(R0),'rref',[r.tolist() for i,r in sorted(R0.items())])
        else: print(s,p,h,'rank',len(R0))

if __name__=='__main__':
    for s in map(int,sys.argv[1:] or [2,3,4]):
        for p in (101,2,3,5,7): run(s,p,40)
