#!/usr/bin/env python3
"""Low-codimension K-theoretic image of the Segre incidence, indecomposable quotient."""
from math import comb
from itertools import product
import json
def C(n,k):
    if k<0:return 0
    if n<0:return (-1)**k*comb(k-n-1,k)
    return comb(n,k) if 0<=k<=n else 0
def erank(A,P):
    basis={}
    for x in A:
        z=[v%P for v in x]
        while any(z):
            pos=next(i for i,v in enumerate(z) if v)
            if pos not in basis:
                a=pow(z[pos],-1,P);basis[pos]=[v*a%P for v in z];break
            a=z[pos];z=[(x-a*y)%P for x,y in zip(z,basis[pos])]
    return len(basis)
def coeff(a,b,c):
    p=a-1;s=b-1;q=p+s+1
    F=[]
    # Basis of K(X) from O(m,l), 0<=m<=p and 0<=l<=s.
    for m,l in product(range(p+1),range(s+1)):
        f=[sum((-1)**k*C(q-d,k)*C(p+m-d-k,p)*C(s+l-d-k,s) for k in range(q-d+1)) for d in range(1,c+1)]
        F.append(f)
    # det Q* times D generic class for t=1, modulo codim >=q.
    T=[(-1)**d*(a*C(q-d,s-d)-q*sum((-1)**(p-j)*C(q-d,q-j-d) for j in range(p+1))) for d in range(1,c+1)]
    return F,T
def primes(x):
    return [p for p in range(2,x+1) if all(p%d for d in range(2,int(p**.5)+1))]
def main():
    z=[]
    for a in range(2,21):
      for b in range(a,21):
        p=a-1;s=b-1; q=p+s+1;c=min(q-1,p*s)
        F,T=coeff(a,b,c)
        ans=[]
        for l in primes(79):
          n=min(c,l-1,a,b)
          AA=[x[:n] for x in F]
          if erank(AA,l)==erank(AA+[T[:n]],l):continue
          lo=1;hi=n
          while lo<hi:
            m=(lo+hi)//2
            A0=[x[:m] for x in F]
            if erank(A0,l)<erank(A0+[T[:m]],l):hi=m
            else:lo=m+1
          ans.append([l,lo])
        if ans:z.append([a,b,ans])
    print(json.dumps(z,indent=2))
if __name__=='__main__':main()
