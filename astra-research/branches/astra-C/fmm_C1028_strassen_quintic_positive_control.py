#!/usr/bin/env python3
"""Replay Strassen exact in three fields after 7-node degree-five head interpolation."""
from itertools import product

class FF:
    def __init__(self,p,m=1, poly=0):
        self.p,self.m,self.poly=p,m,poly
        self.q=p**m
    def add(self,a,b):
        p=self.p;n=0;z=1
        for _ in range(self.m):
            n+=z*((a+b)%p);z*=p;a//=p;b//=p
        return n
    def sc(self,a,b):
        p=self.p;n=0;z=1
        for _ in range(self.m):
            n+=z*((a*b)%p);z*=p;a//=p
        return n
    def neg(self,a):
        return self.sc(a,self.p-1)
    def mul(self,a,b):
        p,m=self.p,self.m;acc=0
        for _ in range(m):
            acc=self.add(acc,self.sc(a,b%p));b//=p
            carry=a//(p**(m-1));a=(a*p)%self.q
            a=self.add(a,self.neg(self.sc(self.poly,carry)))
        return acc
    def inv(self,a):
        assert a
        return next(v for v in range(1,self.q)if self.mul(v,a)==1)
    def sum(self,X):
        a=0
        for x in X:a=self.add(a,x)
        return a
    def polyadd(self,A,B):
        out=[0]*max(len(A),len(B))
        for i,x in enumerate(A):out[i]=x
        for i,x in enumerate(B):out[i]=self.add(out[i],x)
        return out
    def polylin(self,A,z):
        return self.polyadd([self.neg(self.mul(a,z))for a in A],[0]+A)
    def ev(self,A,z):
        s=0
        for a in A[::-1]:s=self.add(self.mul(s,z),a)
        return s

# Row-major a,b,c,d; standard Strassen convention.
A=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
B=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
C=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]

def test(F):
    p=F.p; nodes=list(range(1,8)); assert nodes[-1]<F.q
    v=1 if p!=3 else -1
    w=-(2+v)
    mu=[1,1,w,w,v,-1,-v]
    assert all(x%p for x in mu)
    assert all(sum(a[j]*u for a,u in zip(A,mu))%p==0 for j in range(4))
    P=[[0]for _ in range(4)]
    scaled=[]
    for i,zi in enumerate(nodes):
        den=1
        base=[1]
        for j,zj in enumerate(nodes):
            if i==j:continue
            base=F.polylin(base,zj)
            den=F.mul(den,F.add(zi,F.neg(zj)))
        vals=[F.mul(F.mul(mu[i]%p,den),x%p) for x in A[i]]
        scaled.append(vals)
        for j,a in enumerate(A[i]):
            scalar=mu[i]*a%p
            P[j]=F.polyadd(P[j],[F.mul(scalar,v0)for v0 in base])
    assert all(len(pol)==7 and pol[6]==0 for pol in P)
    assert [list(F.ev(f,z)for f in P)for z in nodes]==scaled
    for i,j,k in product(range(4),repeat=3):
        value=F.sum(
            F.mul(F.mul(F.mul(F.ev(P[i],z),B[g][j]%p),C[g][k]%p),
                  F.inv(next(F.mul(scaled[g][u],F.inv(A[g][u]%p))
                             for u in range(4) if A[g][u]%p)))
            for g,z in enumerate(nodes))
        assert value==int(i//2==k//2 and i%2==j//2 and j%2==k%2)
    print("PASS q",F.q,"coefficients",64,"interpolants",P)

if __name__=="__main__":
    test(FF(2,3,3))  # x^3+x+1
    test(FF(3,2,1))  # x^2+1
    test(FF(11))
