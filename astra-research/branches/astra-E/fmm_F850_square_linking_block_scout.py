#!/usr/bin/env python3
"""Projected Koszul link rank between a deleted B and C direction, per physical overlap rank."""
from itertools import combinations
from math import comb
from random import Random
import argparse

def reduce_basis(M,p):
    nr=len(M); nc=len(M[0]); n=0
    for j in range(nc):
        k=next((k for k in range(n,nr) if M[k][j]),None)
        if k is None:continue
        M[n],M[k]=M[k],M[n]; vv=pow(M[n][j],-1,p)
        M[n]=[(x*vv)%p for x in M[n]]
        for k in range(nr):
            if k!=n and M[k][j]:
                v=M[k][j]
                M[k]=[(x-v*y)%p for x,y in zip(M[k],M[n])]
        n+=1
        if n==nr:break
    return n

def inv_native(s,Z,p):
    q=2*s-1
    small=list(combinations(range(q),s-1)); big=list(combinations(range(q),s)); assert len(small)==len(big)
    L=len(small); bs={x:i for i,x in enumerate(big)}
    n=s*L
    out=[[0]*n+[int(a==j) for j in range(n)] for a in range(n)]
    for i in range(s):
        for j in range(s):
            for t,I in enumerate(small):
                for z in range(q):
                    if z not in I and Z[i][j][z]:
                        row=bs[tuple(sorted(I+(z,)))]
                        out[i*L+row][j*L+t]=Z[i][j][z]*(-1 if sum(u<z for u in I)%2 else 1)%p
    # Invert only against leading n columns
    for j in range(n):
        k=next((k for k in range(j,n) if out[k][j]),None)
        if k is None:return
        out[j],out[k]=out[k],out[j]; x=pow(out[j][j],-1,p)
        out[j]=[u*x%p for u in out[j]]
        for k in range(n):
            if k!=j and out[k][j]:
                c=out[k][j]
                out[k]=[(x-c*y)%p for x,y in zip(out[k],out[j])]
    return out,L

def scout(s,p,reps):
    q=2*s-1; r=Random(850)
    tests=[[[[int(k==i+j) for k in range(q)] for j in range(s)] for i in range(s)]]
    tests.extend([[[r.choices(range(p),k=q) for j in range(s)] for i in range(s)] for _ in range(reps)])
    best=[0]*s
    for ii,Z in enumerate(tests):
        k=inv_native(s,Z,p)
        if k is None:
            print('skip native singular',s,p,ii,flush=True)
            continue
        inv,L=k
        rank=[]
        for cut in range(1,s+1):
            X=[[sum(inv[u*L+i][s*L+u*L+j] for u in range(cut))%p for j in range(L)] for i in range(L)]
            rank.append(reduce_basis(X,p))
        delta=comb(2*s-2,s-1)
        best=[max(x,y) for x,y in zip(best,rank)]
        print('s,p,trial,size,delta,needed,ranks',s,p,ii,L,delta,L-delta//s+1,rank,flush=True)
    print('best',s,p,best,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--smax',type=int,default=5)
    a.add_argument('--reps',type=int,default=5)
    a.add_argument('--p',type=int,default=101)
    w=a.parse_args()
    for s in range(2,w.smax+1):scout(s,w.p,w.reps)
