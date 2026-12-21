#!/usr/bin/env python3
from itertools import combinations, product
from math import comb
from random import Random
import json
P=1009

def det(A):
    A=[list(r) for r in A]
    ans=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]%P),None)
        if i is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];ans=-ans
        x=A[j][j]%P;ans=ans*x%P;y=pow(x,-1,P)
        for i in range(j+1,len(A)):
            h=A[i][j]*y%P
            if h:
                for l in range(j+1,len(A)):A[i][l]=(A[i][l]-h*A[j][l])%P
    return ans%P

def wedge(S,T,v):
    diff=set(T)-set(S)
    if len(diff)!=1 or not set(S)<=set(T):return 0
    h,=diff
    return (-1)**sum(i<h for i in S)*v[h]

def check_compounds(rng):
    cases=0
    for a in range(3,7):
        for p in range(1,a-1):
            S=list(combinations(range(a),p)); T=list(combinations(range(a),p+1))
            D=comb(a-1,p); dR=comb(a-2,p-1)
            for piv in range(a):
                rem=[s for s in S if piv not in s]
                vectors=[]
                for j in range(a):
                    if j==piv:continue
                    vectors.append([int(i==j) if i!=piv else -1 for i in range(a)])
                for _ in range(12):
                    v=[rng.randrange(1,P) for i in range(a)]
                    inv=pow(v[piv],-1,P)
                    psi=[[z if z>=0 else -v[j]*inv%P for z in row] for j,row in zip((j for j in range(a) if j!=piv),vectors)]
                    u={j:i for i,j in enumerate(x for x in range(a) if x!=piv)}
                    A=rng.sample(T,D); B=rng.sample(S,D)
                    M=det([[wedge(s,t,v) for s in B] for t in A])
                    L=det([[wedge(s,t,v) for s in rem] for t in A])*pow(inv,dR,P)%P
                    R=det([[det([[psi[u[i]][j] for j in s] for i in r]) for s in B] for r in rem])*pow(v[piv],dR,P)%P
                    assert M==(L*R)%P,(a,p,piv)
                    cases+=1
    return cases

def matrix(m,k,bank):
    a=m+k-1;p=k-1
    S=list(combinations(range(a),p)); T=list(combinations(range(a),p+1))
    return [[wedge(s,t,bank[i][j])%P for i in range(m) for s in S] for j in range(k) for t in T]

def first_order(A,B):
    A=[[(x%P,y%P) for x,y in zip(a,b)] for a,b in zip(A,B)]
    D=len(A); pref=1
    for j in range(D):
        pair=next(((i,l) for i in range(j,D) for l in range(j,D) if A[i][l][0]),None)
        if pair is None:
            assert j==D-1
            return pref*A[j][j][1]%P
        i,l=pair
        if i!=j:A[i],A[j]=A[j],A[i];pref=-pref
        if l!=j:
            for row in A:row[l],row[j]=row[j],row[l]
            pref=-pref
        z,d=A[j][j];pref=pref*z%P
        inv=pow(z,-1,P)
        for i in range(j+1,D):
            c,e=A[i][j]
            v=c*inv%P;w=(e-d*v)*inv%P
            for l in range(j+1,D):
                x,y=A[i][l];u,q=A[j][l]
                A[i][l]=((x-v*u)%P,(y-v*q-w*u)%P)
    raise AssertionError("erased matrix invertible")

def check_erasure(rng):
    cases=0
    for m,k in product(range(2,5),repeat=2):
        a=m+k-1;s=k-1
        for _ in range(2):
            U=[[0 if h>=s and i==0 else rng.randrange(1,P) for i in range(m)] for h in range(a)]
            G=[[0 if h<s and j==0 else rng.randrange(1,P) for j in range(k)] for h in range(a)]
            bank=[[[U[h][i]*G[h][j]%P for h in range(a)] for j in range(k)] for i in range(m)]
            A=matrix(m,k,bank);assert det(A)==0
            ds=[]
            for h in range(s,a):
                E=[[[int(i==0 and j==0 and t==h) for t in range(a)] for j in range(k)] for i in range(m)]
                ds.append(first_order(A,matrix(m,k,E)))
            assert any(ds),(m,k)
            cases+=1
    return cases
if __name__=="__main__":
    rng=Random(97031)
    c=check_compounds(rng);e=check_erasure(rng)
    print(json.dumps({"exact_field":P,"compound_factor_minors":c,"one_erasure_transverse_charts":e},sort_keys=True))
