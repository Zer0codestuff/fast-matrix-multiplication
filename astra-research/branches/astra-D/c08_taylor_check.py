"""Reproduce the second triangular incidence by exact interpolation, before any degree restriction."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import json

def add(A,B):return [(A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0) for i in range(max(len(A),len(B)))]
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):C[i+j]+=x*y
    return C
def evalp(p,x):return sum(c*x**i for i,c in enumerate(p))
def lagrange(X,Y):
    f=[0]
    for i,x in enumerate(X):
        d=Q(Y[i]);p=[1]
        for j,z in enumerate(X):
            if j!=i:p=mul(p,[-z,1]);d/=x-z
        f=add(f,[d*t for t in p])
    return f
def fixture(w,k=2):
    X=list(range(w));Y=list(range(2*w-1))
    edges=set();diag=0;bad=0;checked=0;vals={}
    for i,j,hin in product(X,X,X):
        a=lagrange(X,[int(j==h) for h in X])
        P=lagrange(Y,[evalp(a,y)*(y-i)**hin for y in Y])
        V=[sum(p*comb(t,hout)*i**(t-hout) for t,p in enumerate(P) if t>=hout) for hout in X]
        for h,v in enumerate(V):
            if v:edges.add((i,j,hin,h))
            if hin==h:
                assert v==int(i==j);diag+=1
            if hin>h:
                assert not v
            if h!=hin and v:bad+=1
            checked+=1
        vals[i,j,hin]=V
    assert bad
    good=[q for q in product(X,repeat=k) if sum(q)==k*(w-1)//2]
    assert len(good)>=w**k/(k*(w-1)+1)
    for A,B in product(edges,repeat=2):
        i,j,x,y=A;h,l,t,s=B
        if x+t==y+s: assert x==y and t==s and i==j and h==l
    return dict(w=w,checked=checked,exact_diagonal=diag,nonzero_strict_errors=bad,tensor_power=k,aligned_columns=len(good))
Z=[fixture(i) for i in range(2,7)]
with Path('c08_taylor_check_result.json').open('x') as q:json.dump(Z,q,indent=2);q.write('\n')
print(json.dumps(Z))
