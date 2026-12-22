#!/usr/bin/env python3
from fractions import Fraction as F
import json
class E:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a,self.b=F(a),F(b)
    def __add__(x,y):
        if not isinstance(y,E): y=E(y)
        return E(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return E(-x.a,-x.b)
    def __sub__(x,y):return x+-y
    def __mul__(x,y):
        if not isinstance(y,E):y=E(y)
        return E(x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b)
    __rmul__=__mul__
    def __truediv__(x,y):
        if not isinstance(y,E):y=E(y)
        n=y.a*y.a-y.a*y.b+y.b*y.b
        return x*E((y.a-y.b)/n,-y.b/n)
    def __eq__(x,y):
        if not isinstance(y,E):y=E(y)
        return (x.a,x.b)==(y.a,y.b)
    def conj(x):return E(x.a-x.b,-x.b)
    def mod(x,p):
        return tuple(v.numerator*pow(v.denominator,-1,p)%p for v in (x.a,x.b))
def ident(n):return [[E(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[E(0) if i!=j else v[i] for j in range(len(v))] for i in range(len(v))]
def trans(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in trans(B)] for a in A]
def scale(x,A):return [[x*y for y in row] for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def inv(A):
    n=len(A)
    W=[a+b for a,b in zip(A,ident(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if W[i][j]!=0)
        W[i],W[j]=W[j],W[i]
        t=W[j][j]
        W[j]=[x/t for x in W[j]]
        for i in range(n):
            if i!=j:
                t=W[i][j]
                W[i]=[x-t*y for x,y in zip(W[i],W[j])]
    return [w[n:] for w in W]
def mod(A,p):return [[x.mod(p) for x in a] for a in A]
def shears(n,moves):
    A=ident(n)
    for i,j,c in moves:
        B=ident(n);B[i][j]=E(c)
        A=mul(A,B)
    return A
n=4
I=ident(n)
U=shears(n,[(0,1,3),(3,2,-1),(1,3,7),(0,2,2)])
W=shears(n,[(1,0,5),(3,1,-1),(2,3,1),(3,0,-13),(0,3,-4)])
C=[[E(x) for x in v] for v in [(1,1,0,1),(0,32,1,1)]]
B=[mul(mul(U,diag(v)),inv(W)) for v in C]
# For all four F2 linear combinations a native diagonal entry vanishes.
assert all(any((a*C[0][j]+b*C[1][j]).mod(2)==(0,0) for j in range(n)) for a in range(2) for b in range(2))
k=48
Wtrial=mul(W,shears(n,[(0,1,1<<(k-5))]))
check=[]
for theta in (E(0,1),E(-1,-1)):
    A=add(B[0],scale(theta,B[1])); Ai=inv(A)
    D=[mul(Ai,Z) for Z in B]
    lam=[[C[i][j]/(C[0][j]+theta*C[1][j]) for j in range(n)] for i in range(2)]
    assert all(mod(mul(mul(inv(Wtrial),D[i]),Wtrial),1<<k)==mod(diag(vals),1<<k) for i,vals in enumerate(lam))
    # Spectral projectors are computed from the actual matrices, without W.
    P=[]
    for j in range(n):
        Z=I
        for ell in range(n):
            if j!=ell: Z=mul(Z,scale(E(1)/(lam[1][j]-lam[1][ell]),add(D[1],scale(-lam[1][ell],I))))
        assert all(x.b==0 and x.a.denominator==1 for row in Z for x in row)
        assert mul(Z,Z)==Z
        assert all(mul(Z,Q)==scale(0,I) for Q in P)
        assert all(mul(D[i],Z)==scale(lam[i][j],Z) for i in range(2))
        P.append(Z)
    assert add(add(P[0],P[1]),add(P[2],P[3]))==I
    Wnew=trans([trans(mul(P[j],Wtrial))[j] for j in range(n)])
    assert Wnew==W
    assert mod(Wnew,1<<(k-5))==mod(Wtrial,1<<(k-5))
    assert mod(Wnew,1<<(k-4))!=mod(Wtrial,1<<(k-4))
    newU=trans([trans(mul(B[0 if C[0][j]!=0 else 1],Wnew))[j] for j in range(n)])
    assert newU==U
    assert all(mul(mul(newU,diag(v)),inv(Wnew))==b for v,b in zip(C,B))
    check.append(P)
assert check[0]==check[1]
print(json.dumps(dict(status='PASS',shape=[4,4,2],base_unit_slices_mod2=0,unramified_degree=2,precision=k,closest_joint_pair_difference_valuation=5,common_residue_precision=k-5,galois_conjugates=2,descending_projectors=4,all_coefficients_reconstructed=32)))
