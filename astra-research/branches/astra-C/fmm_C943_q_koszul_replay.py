#!/usr/bin/env python3
from itertools import combinations,product
from fmm_C935_subfield_rectangle_replay import field
def fieldtab(p,f):
    Q,A,N,M,P=field(p,f)
    return Q,[[A(i,j) for j in range(Q)] for i in range(Q)],[N(i) for i in range(Q)],[[M(i,j) for j in range(Q)] for i in range(Q)],P
def modrank(rows,n,A,N,M):
    basis={}
    inv=[0]+[row.index(1) for row in M[1:]]
    for row in rows:
        while row:
            i=min(row)
            if i not in basis:
                a=inv[row[i]]
                basis[i]={k:M[a][x] for k,x in row.items()}
                break
            c=N[row[i]]
            for j,x in basis[i].items():
                a=A[row.get(j,0)][M[c][x]]
                if a: row[j]=a
                else: row.pop(j,None)
    return len(basis)
def central(degree,q,A,N,M,P):
    n=2*degree+1
    C=list(combinations(range(n),degree))
    R={s:i for i,s in enumerate(combinations(range(n),degree+1))}
    rows=[{} for s in R]
    for j,S in enumerate(C):
        for i in range(n):
            if i not in S:rows[R[tuple(sorted(S+(i,))) ]][j]=P(q,sum(u<i for u in S))
    return len(C),modrank(rows,len(C),A,N,M)
def witness_sign():
    p=2;n=5;prime=7;q=3;lam=(-q)%prime;K=3
    assert pow(lam,K,prime)==1 and pow(q,n+1,prime)==1
    cnt=0
    for b in product(range(K),repeat=n):
        for S in combinations(range(n),p):
            a=tuple((b[j]+int(j in S))%K for j in range(n))
            for i in range(n):
                if i in S:continue
                T=set(S+(i,))
                aa=[(a[j]+int(j==i))%K for j in range(n)]
                assert tuple((aa[j]-int(j in T))%K for j in range(n))==b
                raw=(pow(lam,sum(a[:i]),prime)*(-1)**sum(j<i for j in S))%prime
                cs=pow(lam,sum(sum(b[:j]) for j in S),prime)
                ct=pow(lam,sum(sum(b[:j]) for j in T),prime)
                assert cs*raw%prime==ct*pow(q,sum(j<i for j in S),prime)%prime
                cnt+=1
    print("full F7 p2 reduced coefficients/invariants",cnt)
if __name__=="__main__":
    witness_sign()
    for ch,poly in [(3,[1,2,0]),(2,[1,0,1,0,0])]:
        Q,A,N,M,P=fieldtab(ch,poly)
        q=next(r for r in range(2,Q) if len({P(r,j) for j in range(Q-1)})==Q-1)
        for p in (1,2,3,4,5):
            n,r=central(p,q,A,N,M,P)
            assert n==r
            print("F",Q,"weighted degree",p,"size/rank",n,r)
        if ch==3:
            n,r=central(5,1,A,N,M,P)
            assert r<n
            print("F27 unweighted degree5 rejection size/rank",n,r)
    print("ALL PASS")

