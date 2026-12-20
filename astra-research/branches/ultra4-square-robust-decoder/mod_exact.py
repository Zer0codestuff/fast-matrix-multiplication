#!/usr/bin/env python3
"""Small, exact field linear algebra for the recovery replay."""
import numpy as np
P=251

def rref(A,p=P):
    A=np.array(A,dtype=np.int64,copy=True)%p
    n,m=A.shape;i=0;C=[]
    for j in range(m):
        J=np.flatnonzero(A[i:,j])
        if not len(J):continue
        k=int(J[0])+i
        if k!=i:A[[i,k]]=A[[k,i]]
        A[i]=(A[i]*pow(int(A[i,j]),-1,p))%p
        K=np.flatnonzero(A[:,j]);K=K[K!=i]
        A[K]=(A[K]-A[K,j,None]*A[i])%p
        C.append(j);i+=1
        if i==n:break
    return A,C

def rank(A,p=P):
    return len(rref(A,p)[1])

def kernel(A,p=P):
    Z,C=rref(A,p);m=Z.shape[1];I=sorted(set(range(m))-set(C))
    H=np.eye(m,dtype=np.int64)[:,I]
    if C:
        H[C]=-Z[:len(C),I]%p
    return H

def inverse(A,p=P):
    n=len(A)
    Z,C=rref(np.hstack((A,np.eye(n,dtype=np.int64))),p)
    assert C==list(range(n)),C
    return Z[:,n:]

def solve(A,b,p=P):
    A=np.asarray(A,dtype=np.int64);b=np.asarray(b,dtype=np.int64)
    Z,C=rref(np.hstack((A,b[:,None])),p)
    if C and C[-1]==A.shape[1]:return None
    x=np.zeros(A.shape[1],dtype=np.int64);x[C]=Z[:len(C),-1]
    assert np.array_equal(A@x%p,b%p)
    return x

def det(A,p=P):
    A=np.array(A,dtype=np.int64,copy=True)%p
    n=len(A);D=1
    for i in range(n):
        S=np.flatnonzero(A[i:,i])
        if not len(S):return 0
        j=int(S[0])+i
        if i!=j:A[[i,j]]=A[[j,i]];D=-D
        u=int(A[i,i]);D=D*u%p
        A[i+1:]=(A[i+1:]-(A[i+1:,i,None]*pow(u,-1,p)%p)*A[i])%p
    return D%p

def poly_trim(a,p=P):
    out=[int(x)%p for x in a]
    while out and not out[-1]:out.pop()
    return out
def poly_rem(a,b,p=P):
    a=poly_trim(a,p);b=poly_trim(b,p);q=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b);x=a[-1]*q%p
        for j,y in enumerate(b):a[k+j]=(a[k+j]-x*y)%p
        while a and not a[-1]:a.pop()
    return a
def deriv(a,p=P):return poly_trim([i*x for i,x in enumerate(a)][1:],p)
def gcd(a,b,p=P):
    a=poly_trim(a,p);b=poly_trim(b,p)
    while b:a,b=b,poly_rem(a,b,p)
    return [x*pow(a[-1],-1,p)%p for x in a] if a else []
def peval(f,x,p=P):
    y=0
    for a in f[::-1]:y=(y*x+a)%p
    return y
def vandermonde(xs,k,p=P):
    return np.array([[pow(int(x),j,p)for j in range(k)]for x in xs],dtype=np.int64)
def act(T,G,p=P):
    for i,M in enumerate(G):
        T=np.moveaxis(np.tensordot(M,T,axes=(1,i)),0,i)%p
    return T
