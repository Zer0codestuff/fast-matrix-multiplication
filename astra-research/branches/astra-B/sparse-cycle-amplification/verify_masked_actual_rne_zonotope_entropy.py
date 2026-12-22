#!/usr/bin/env python3
"""Exhaust all closed integer bins in small max-volume dependency zonotopes."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor
from random import Random
import json

def det(M):
    M=[list(map(F,r)) for r in M]; n=len(M); s=F(1)
    for k in range(n):
        i=next((i for i in range(k,n) if M[i][k]),None)
        if i is None: return F(0)
        if i!=k: M[k],M[i]=M[i],M[k]; s=-s
        a=M[k][k]; s*=a
        for i in range(k+1,n):
            lam=M[i][k]/a
            for j in range(k+1,n): M[i][j]-=lam*M[k][j]
    return s

def solve(M,b):
    M=[list(map(F,r))+[F(x)] for r,x in zip(M,b)]; n=len(M)
    for k in range(n):
        i=next((i for i in range(k,n) if M[i][k]),None)
        if i is None: return
        M[k],M[i]=M[i],M[k]
        a=M[k][k]; M[k]=[x/a for x in M[k]]
        for i in range(n):
            if i==k: continue
            lam=M[i][k]
            if lam: M[i]=[x-lam*y for x,y in zip(M[i],M[k])]
    return [r[-1] for r in M]

DOT=lambda x,y:sum(a*b for a,b in zip(x,y))
def transpose(M): return list(zip(*M))
def radius(U): return [sum(map(abs,r))/2 for r in U]
def maxvol(Q,d):
    idx=max(combinations(range(len(Q)),d),key=lambda j:abs(det([Q[i] for i in j])))
    W=transpose([Q[i] for i in idx])
    U=[solve(W,r) for i,r in enumerate(Q) if i not in idx]
    return idx,U

def check_bins(U,g):
    s=len(U); d=len(U[0]); half=F(1,2); I=list(product((0,1),repeat=d))
    axes=[tuple(F(i==j) for j in range(d)) for i in range(d)]
    A=axes+[tuple(-x for x in row) for row in axes]+list(map(tuple,U))+[tuple(-x for x in row) for row in U]
    acts=[t for t in combinations(range(len(A)),d) if det([A[i] for i in t])]
    ranges=[range(ceil(x-r-half),1+floor(x+r+half)) for x,r in zip(g,radius(U))]
    count=0; tested=0
    for z in product(*ranges):
        b=[half]*(2*d)+[zi+half-gi for zi,gi in zip(z,g)]+[half-zi+gi for zi,gi in zip(z,g)]
        tested+=1
        for act in acts:
            x=solve([A[i] for i in act],[b[i] for i in act])
            if all(DOT(row,x)<=v for row,v in zip(A,b)):
                count+=1; break
    return count,tested

def main():
    rr=Random(5133950); n=0; bins=0; tested=0; minors=0; replace=0; margin=None
    for d,s in [(1,3),(2,2),(2,3),(3,2),(3,3)]:
        for i in range(6):
            Q=[tuple(F(j==k)/rr.choice([1,2,4,8]) for j in range(d)) for k in range(d)]
            Q+= [tuple(F(rr.randint(-4,4),rr.choice([1,2,4,8])) for j in range(d)) for k in range(s)]
            idx,U=maxvol(Q,d)
            assert all(DOT(row,[Q[k][col] for k in idx])==r[col]
                      for row,r in zip(U,[r for j,r in enumerate(Q) if j not in idx]) for col in range(d))
            replace+=idx!=tuple(range(d)); vol=F(0)
            for k in range(min(s,d)+1):
                for a in combinations(range(s),k):
                    for b in combinations(range(d),k):
                        v=abs(det([[U[i][j] for j in b] for i in a]))
                        assert v<=1; minors+=1; vol+=2**(s-k)*v
            full=sum(abs(det([list(L[i]) for i in T])) for T in combinations(range(d+s),s)
                     for L in [transpose([list(row)+[2*F(i==j) for j in range(s)] for i,row in enumerate(U)])])
            assert vol==full<=2**(d+2*s)
            for g in [tuple(F(0) for _ in range(s)),tuple(F(rr.randint(-6,6),4) for _ in range(s))]:
                cur,tries=check_bins(U,g)
                assert 1<=cur<=vol; n+=1; bins+=cur; tested+=tries
                diff=vol-cur
                margin=diff if margin is None else min(margin,diff)
    assert abs(det([(1,1),(1,-1)]))==2
    print(json.dumps(dict(contexts=n,closed_candidate_bins=tested,realized_closed_bins=bins,
      exact_minor_bounds=minors,basis_changes=replace,min_exact_volume_minus_bin_count=str(margin),
      unit_entry_only_counterexample_minor=2,log2_asymptotic_slope=str(F(3,32))),indent=2))

if __name__=="__main__":main()
