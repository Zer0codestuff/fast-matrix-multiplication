#!/usr/bin/env python3
"""Seven-gate width-three literal feature tape over Z[1/2]."""
from fractions import Fraction as Q
import itertools, json, random
from pathlib import Path
X=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1))
I=lambda m: [[int(i==j) for j in range(m)] for i in range(m)]
def inv(t):
    m=len(t); M=[[Q(v) for v in x+y] for x,y in zip(t,I(m))]
    d=Q(1)
    for i in range(m):
        j=next(j for j in range(i,m) if M[j][i])
        M[i],M[j]=M[j],M[i]
        t=M[i][i]; d*=t*(-1 if i!=j else 1); M[i]=[x/t for x in M[i]]
        for j in range(m):
            if j!=i:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    assert [row[:m] for row in M]==I(m)
    return [x[m:] for x in M],d
A=[];B=[];al=[]
for i in range(4):
    a=[];b=[];c=[]
    for x,y,z in X:
        f,g=((y,z),(x,z),(x,y),(x-y,x-z))[i]
        assert not f or not g or f==g
        w=f if f==g else 0
        D=[w-f,w-g,w]; c.append(w)
        nz=[j for j in range(3) if D[j]]
        assert len(nz)<=1
        e=nz[0] if nz else 0
        a.append(D); b.append([int(j==e) for j in range(3)])
    A.append(a);B.append(b);al.append(c)
J=al+[list(v) for v in zip(*X)]
Wi,det=inv(J)
W=list(zip(*Wi))[:4]
assert abs(det)==2 and all(v.denominator in (1,2) for row in W for v in row)
Z=lambda i,x,u,y,v: sum(W[i][j]*A[x][j][u]*B[y][j][v] for j in range(7))
good=0;bank=[]
for i,x,y,u,v in itertools.product(range(4),range(4),range(4),range(3),range(3)):
    c=Z(i,x,u,y,v)
    if x==y:
        assert c == (i==x and u==v)
        good+=1
    elif c:
        bank.append([i,x,u,y,v,str(c)])
assert good==144
# Physically replay ordered 2×2 products modulo 3, 5, 9 and 25.
rng=random.Random(31874)
mout=0
for mod in (3,5,9,25):
    def scale(a,X):
        a=Q(a); v=a.numerator*pow(a.denominator,-1,mod)
        return tuple(v*b%mod for b in X)
    def mm(A,B):
        return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%mod for i in range(2) for j in range(2))
    def add(L):
        z=[0,0,0,0]
        for X in L:z=[(a+b)%mod for a,b in zip(z,X)]
        return tuple(z)
    for _ in range(30):
        P=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(3)] for j in range(4)]
        Qv=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(3)] for j in range(4)]
        C=[]
        for j in range(7):
            a=add(scale(A[x][j][u],P[x][u]) for x in range(4) for u in range(3))
            b=add(scale(B[y][j][v],Qv[y][v]) for y in range(4) for v in range(3))
            C.append(mm(a,b))
        for i in range(4):
            got=add([scale(W[i][j],C[j]) for j in range(7)]+
                    [scale(-Q(c),mm(P[x][u],Qv[y][v])) for q,x,u,y,v,c in bank if q==i])
            want=add(mm(P[i][u],Qv[i][u]) for u in range(3))
            assert got==want
            mout+=1
out=dict(k=4,w=3,private_products=7,data_ring="associative unital, 2 centrally invertible",
         features=X,coefficient_matrix=J,coefficient_matrix_det=str(det),
         A_by_position=A,B_by_position=B,output_decoder=[[str(v) for v in row] for row in W],
         exact_desired_coefficient_checks=good,ordered_matrix_ring_outputs=mout,bank_crossings=bank)
Path(__file__).with_name("PRIVATE-WIDTH3-EXCESS3-NONFANO-UNIVERSAL-ODD-WITNESS.json").write_text(json.dumps(out,indent=2)+"\n")
print("PASS",det,good,mout,len(bank))
