"""Small exact checks of homogeneous kernel dimensions and mixed generic ranks."""
from itertools import product
from pathlib import Path
import json
def rank(A,p):
    A=[list(a) for a in A]
    if not A:return 0
    m,n=len(A),len(A[0])
    c=0
    for j in range(n):
        k=next((k for k in range(c,m) if A[k][j]%p),None)
        if k is None:continue
        A[k],A[c]=A[c],A[k];q=pow(A[c][j],-1,p)
        A[c]=[q*v%p for v in A[c]]
        for k,r in enumerate(A):
            if k!=c and r[j]%p:
                h=r[j];A[k]=[(s-h*t)%p for s,t in zip(r,A[c])]
        c+=1
        if c==m:break
    return c
def full(a,b):
    return [[a[i-j] if 0<=i-j<len(a) else 0 for j in range(b)] for i in range(len(a)+b-1)]
def mid(a,b):
    m=len(a)
    F=full(a,m+b-1)
    return F[m-1:m+b-1]
def ker_hom(B,d,p,left):
    X,Y=[(-(1 if i else 0),B) for i in (0,1)] # actual data below
    V=full([1,0],B);W=full([0,1],B)
    if left:V=[list(r) for r in zip(*V)];W=[list(r) for r in zip(*W)]
    m,n=len(V),len(V[0])
    P=[[0]*(n*(d+1)) for _ in range(m*(d+2))]
    for j in range(d+1):
        for i,k in product(range(m),range(n)):
            P[m*j+i][n*j+k]+=V[i][k];P[m*(j+1)+i][n*j+k]+=W[i][k]
    return n*(d+1)-rank(P,p)
results,penc=0,0
for p in (2,3,5,7):
    for a,b in product(range(1,5),range(1,6)):
        for A in product(range(p),repeat=a):
            if not any(A):continue
            assert rank(full(A,b),p)==rank(mid(A,b),p)==b
            results+=2
    for b,d in product(range(1,9),range(11)):
        assert ker_hom(b,d,p,True)==max(0,d-b+1)
        assert ker_hom(b,d,p,False)==0
        penc+=2
doc=dict(coefficient_rank_checks=results,homogeneous_pencil_checks=penc,field_characteristics=[2,3,5,7])
print(doc)
if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x') as out:json.dump(doc,out,indent=2);out.write('\n')
