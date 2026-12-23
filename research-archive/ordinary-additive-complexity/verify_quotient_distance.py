#!/usr/bin/env python3
"""Literal power-basis check of monic quotient dual coordinate isomorphism incl repeated roots."""
from itertools import product
import random,json

def rank(A,p):
    A=[list(r)for r in A];n=len(A);m=len(A[0])if n else 0;k=0
    for j in range(m):
        u=next((i for i in range(k,n)if A[i][j]%p),None)
        if u is None:continue
        A[k],A[u]=A[u],A[k];v=pow(A[k][j]%p,-1,p);A[k]=[x*v%p for x in A[k]]
        for i in range(n):
            if i!=k and A[i][j]:v=A[i][j];A[i]=[(a-v*b)%p for a,b in zip(A[i],A[k])]
        k+=1
        if k==n:break
    return k

def check(p,f):
    n=len(f)-1;h=n//2;f=list(f);P=[[1]+[0]*(n-1)]
    for _ in range(2*n-2):
        prev=P[-1];lead=prev[-1];P.append([(-lead*f[0])%p]+[(prev[i-1]-lead*f[i])%p for i in range(1,n)])
    G=[[P[i+j][-1]for j in range(n)]for i in range(n)];assert rank(G,p)==n
    M=G[:n-h];assert all(x==0 for r in M for x in r[:h]);assert rank([r[h:]for r in M],p)==n-h
    test=0
    for a in product(range(p),repeat=n-h):
        if not any(a):continue
        c=[sum(a[k]*M[k][i]for k in range(n-h))%p for i in range(n)];assert not any(c[:h]);assert any(c[h:]);H=[[sum(P[i+j][k]*c[k]for k in range(n))%p for j in range(n)]for i in range(n)];assert rank(H,p)>=h+1;test+=1
    return test

def main():
    R=[]
    for p in (2,3,5):
        for n in range(2,7):
            rng=random.Random(p*1000+n)
            all_f=list(product(range(p),repeat=n))if p**n<=100 else [tuple(rng.randrange(p) for _ in range(n)) for k in range(25)]
            # Include pure powers, cyclic repeated-root cases, and noncyclic monics.
            all_f += [(0,)*n, (p-1,)+(0,)*(n-1), (1,)*n]
            for f in set(all_f):R.append((p,n,check(p,f+(1,))))
    print(json.dumps({'status':'PASS','monic_quotients':len(R),'nonzero_low_degree_covectors':sum(r[2]for r in R)},indent=2))
if __name__=='__main__':main()
