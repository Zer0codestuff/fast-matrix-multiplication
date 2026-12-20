#!/usr/bin/env python3
"""Standalone exact verification of half-only and wider Walsh carriers."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import json


def masks(n, k):
    return [sum(1<<j for j in g) for g in combinations(range(n), k)]


def subs(x):
    y=x
    while True:
        yield y
        if not y:return
        y=(y-1)&x


def parity(x):
    return -1 if x.bit_count()&1 else 1


def dyadic(M):
    r=3
    while comb(r,3)<M:r+=1
    H=masks(r-1,0)+masks(r-1,1)
    S=(masks(r-1,2)+masks(r-1,3))[:M]
    D=H+S; node={u:j for j,u in enumerate(D)};msg={v:i for i,v in enumerate(S)}
    assert len(D)==r+M and all(y in node for x in D for y in subs(x))
    F=[Counter() for x in D]
    for A in D:
        for B in subs(A):
            if B not in msg:continue
            u=(-1 if B.bit_count()&1 else 1)*(1<<(3-A.bit_count()))
            for T in subs(A):
                F[node[T]][msg[B]]+=u*parity(A^T)
    F=[{i:v for i,v in f.items() if v} for f in F]
    # Check the whole input-moment specification, including all zeros.
    for h,A in enumerate(D):
        got=Counter()
        for T,row in zip(D,F):
            for i,a in row.items():
                got[i]+=parity(T&A)*a
        assert {k:v for k,v in got.items() if v}==({h-r:8} if h>=r else {})
    triple=[]
    for A in S:
        J=[i+1 for i in range(r-1) if A>>i&1]
        if len(J)==2:J=[0]+J
        assert len(J)==3
        triple.append(J)
    def ch(T,J):
        R=[int(bool(T>>(j-1)&1)) if j else 0 for j in J]
        return ((R[0]^R[1])<<1)|(R[0]^R[2])
    terms=[]
    for h,A in enumerate(S):
        got=Counter()
        tau=triple[h]
        support=[]
        for i,T in enumerate(D):
            k=ch(T,tau)
            s=parity(T&A)
            support.append((k,s))
            for g,a in F[i].items():
                got[g,k]+=s*a
        assert {k:v for k,v in got.items() if v}=={(h,j):2 for j in range(4)}
        terms.append(support)
    return dict(M=M,r=r,L=len(D),all_coefficients=M*M*16,
                E8_nonzero=sum(map(len,F)),max_E8=max(abs(v) for row in F for v in row.values())),(D,S,F,terms)


def mm2(A,B):
    return [sum(A[2*i+k]*B[2*k+j] for k in range(2))
            for i in range(2) for j in range(2)]


def ring_replay(data,rng,mod):
    D,S,F,terms=data
    M=len(S)
    A=[[rng.randrange(-5,6) for _ in range(4)] for _ in S]
    right=[[[rng.randrange(-5,6) for _ in range(4)]for _ in range(4)]for _ in S]
    left=[[sum(w*A[j][k]for j,w in f.items()) for k in range(4)]for f in F]
    for h in range(M):
        result=[[0]*4 for _ in range(4)]
        for i,(l,c) in enumerate(terms[h]):
            v=mm2(left[i],right[h][l])
            for j in range(4):result[l][j]+=c*v[j]
        for j in range(4):
            expect=mm2(A[h],right[h][j])
            assert all(((a-2*b)%mod if mod else a-2*b)==0
                       for a,b in zip(result[j],expect))
    return M*4


def pivot_select(indices, space, p):
    def column(T):return [parity(S&T)%p for S in space]
    L=len(space);B={};D=[]
    for T in indices:
        v=column(T)
        for i in range(L):
            e=v[i]
            if not e:continue
            if i in B:
                row=B[i]
                for j in range(i,L):v[j]=(v[j]-e*row[j])%p
            else:
                z=pow(e,-1,p)
                for j in range(i,L):v[j]=v[j]*z%p
                B[i]=v
                D.append(T)
                break
        if len(D)==L:break
    assert len(D)==L
    return D


def inverse(A,p):
    n=len(A)
    A=[list(v)+[int(j==i)for j in range(n)] for i,v in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if A[k][i])
        A[k],A[i]=A[i],A[k]
        d=pow(A[i][i],-1,p)
        A[i]=[x*d%p for x in A[i]]
        for k,row in enumerate(A):
            if k!=i and (d:=row[i]):
                for j in range(i,2*n):row[j]=(row[j]-d*A[i][j])%p
    return [v[n:]for v in A]


def simplex_family(M,q,p):
    m=q-1
    while comb(m,q-1)<M:m+=1
    H=[a for i in range(q//2)for a in masks(m,i)]
    S=masks(m,q-1)[:M]
    U=H+S
    D=pivot_select((a for i in range(q)for a in masks(m,i)),U,p)
    A=[[parity(T&S)%p for T in D]for S in U]
    V=inverse(A,p);r=len(H)
    E=[[q*v%p for v in row[r:]] for row in V]
    for h,S in enumerate(S):
        L=[i for i in range(m)if S>>i&1]
        Y=[[0]*M for _ in range(q)]
        for T,row in zip(D,E):
            k=0
            for j,i in enumerate(L,start=1):
                if T>>i&1:k^=j
            s=parity(T&S)
            for i,v in enumerate(row):Y[k][i]=(Y[k][i]+s*v)%p
        assert all(w==int(i==h)for row in Y for i,w in enumerate(row))
    return dict(M=M,q=q,p=p,m=m,r=r,coefficients=M*M*q*q,
                selected_points=D)


def three_char_LHS(rng, trials):
    p=3
    for _ in range(trials):
        u=[rng.randrange(3)for i in range(3)]
        v=[rng.randrange(3)for i in range(3)]
        T=[[a*b%p for b in v]for a in u]
        d=T[0][0];tau=sum(T[j][j]for j in range(3))%p
        B=[[((T[i][j]-(i==j)*d)%p)for j in range(3)]for i in range(3)]
        sig=sum(B[i][i]*B[j][j]-B[i][j]*B[j][i]
                for i,j in combinations(range(3),2))%p
        assert sig==tau*d%p
        b2=sum(B[0][k]*B[k][0]for k in range(3))
        assert (tau*d-b2-d*d)%p==0
        det=sum(B[0][j]*(B[1][(j+1)%3]*B[2][(j+2)%3]-
                          B[1][(j+2)%3]*B[2][(j+1)%3])for j in range(3))
        assert (d**3-tau*d*d+det)%p==0
    return trials


def check_spectrum(q):
    # Pure coefficient checking of the Fourier identity, even when the
    # low-degree module would be too large to materialize for the fixture.
    k=q.bit_length()-1; assert q==1<<k
    M=(1<<(q-1))-1
    C=[sum(1<<(j-1)for j in range(1,q)if (j&u).bit_count()&1)
       for u in range(q)]
    assert C[0]==0 and all(x.bit_count()==q//2 for x in C[1:])
    for T in range(1<<(q-1)):
        mask=0
        for j in range(1,q):
            if T>>(j-1)&1:mask^=j
        for a in range(q):
            assert sum(parity(a&u)*parity(T&(M^b))for u,b in enumerate(C))==(
                q*parity(T) if a==mask else 0)
    return q*(1<<(q-1))


def main():
    rng=Random(519034)
    D=[];rings=0
    for M in [*range(1,41),50,73,91,100,121,160,222,353,500,700,1000,1024]:
        z,data=dyadic(M);D.append(z)
        if M in (1,5,10,19,40,73,121):
            for mod in (0,2,3,4,5,7,8,11,45):rings+=ring_replay(data,rng,mod)
    G=[]
    for q,p,M in ((8,3,1),(8,3,8),(8,5,7),(8,7,9),(8,11,12),(8,13,16),
                  (8,17,36),(4,3,15),(4,7,27)):
        G.append(simplex_family(M,q,p))
    print(json.dumps(dict(dyadic=D,ordered_block_outputs=rings,
                         char3_rank_one_checks=three_char_LHS(rng,1200),
                         general_field_fixtures=G,spectrum=[check_spectrum(q)for q in (4,8,16)]),
                     sort_keys=True,indent=2))


if __name__=='__main__':main()
