#!/usr/bin/env python3
"""Exact rational controls for the backward-error product readout."""
from fractions import Fraction as F
from random import Random
from collections import Counter
import json
r=Random(202612252116); C=Counter()
def mm(A,B):
    n=len(A);m=len(B[0]);k=len(B)
    Z=[[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
    C['rational_reference_products']+=n*m*k;return Z
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def z(n,m):return [[F(0) for j in range(m)] for i in range(n)]
def diag(d):
    Q=z(len(d),len(d))
    for i,x in enumerate(d):Q[i][i]=x
    return Q
def inv(A):
    n=len(A);T=[row[:]+e for row,e in zip(A,I(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if T[j][i]);T[i],T[p]=T[p],T[i]
        a=T[i][i];T[i]=[x/a for x in T[i]]
        for j in range(n):
            if i!=j:
                a=T[j][i];T[j]=[x-a*y for x,y in zip(T[j],T[i])]
    U=[row[n:] for row in T];assert mm(A,U)==I(n);return U
def rnd(x,g):
    q,rem=divmod(x.numerator*g,x.denominator);q+=int(2*rem>x.denominator or (2*rem==x.denominator and q&1));return F(q,g)
def f2(A):return sum(x*x for row in A for x in row)
def power2(k):return F(1<<k) if k>=0 else F(1,1<<-k)
def setb(W,A,i,j):
    for a,row in enumerate(A):W[i+a][j:j+len(row)]=row
for n in (1,2,3,4,5):
    for b in (3,7,12):
        for _ in range(3):
            A=[[F(r.randrange(-2**b,2**b+1)) for j in range(n)] for i in range(n)]
            B=[[F(r.randrange(-2**b,2**b+1)) for j in range(n)] for i in range(n)]
            AB=mm(A,B);a=F(-1,2)
            alpha=power2(-(b+6+(n-1).bit_length()));h=power2(-(4+(n-1).bit_length()))
            assert F(1,128*n*2**b)<=alpha<=F(1,64*n*2**b)
            assert F(1,32*n)<=h<=F(1,16*n)
            lam=[F(1,4)+(j+1)*h for j in range(n)];labels=[a]*n+[F(0)]*n+lam; D=diag(labels)
            H=diag(labels);setb(H,[[alpha*x for x in row] for row in A],0,n);setb(H,[[alpha*x for x in row] for row in B],n,2*n)
            E=I(3*n);setb(E,[[2*alpha*x for x in row] for row in A],0,n)
            setb(E,[[alpha*B[i][j]/lam[j] for j in range(n)] for i in range(n)],n,2*n)
            setb(E,[[alpha**2*AB[i][j]/(lam[j]*(lam[j]-a)) for j in range(n)] for i in range(n)],0,2*n)
            assert mm(H,E)==mm(E,D)
            # Frobenius upper is sometimes looser than the proof's spectral bound; direct block guards suffice.
            assert f2([[E[i][j]-F(i==j) for j in range(3*n)] for i in range(3*n)])<F(1,4)**2
            C['literal_uniform_eigenbasis_identities']+=1
            delta=alpha**2*h*power2(-20);step=delta*power2(-(14+2*(n-1).bit_length()));g=step.denominator*16
            V=[[rnd(E[i][j]+step*r.randrange(-2,3),g) for j in range(3*n)] for i in range(3*n)]
            L=[x+step*r.randrange(-2,3) for x in labels]
            # Arbitrary output scaling and label order; exact dyadic columns only.
            p=list(range(3*n));r.shuffle(p)
            scales=[power2(r.randrange(-20,21))*(1 if r.randrange(2) else -1) for i in p]
            V=[[V[i][j]*scales[k] for k,j in enumerate(p)] for i in range(3*n)];L=[L[j] for j in p]
            assert all(x.denominator & (x.denominator-1)==0 for row in V for x in row)
            H1=mm(mm(V,diag(L)),inv(V));err=f2([[H1[i][j]-H[i][j] for j in range(3*n)] for i in range(3*n)])
            assert err<=delta**2;C['literal_backward_residual_certificates']+=1
            for j,x in enumerate(lam):
                k0=[k for k,y in enumerate(L) if abs(y-x)<=h/4];assert len(k0)==1;k=k0[0]
                bottom=V[2*n+j][k];assert bottom!=0
                for i in range(n):
                    y=x*(x-a)/alpha**2*V[i][k]/bottom
                    assert abs(y-AB[i][j])<F(1,8)
                    assert rnd(y,1)==AB[i][j];C['literal_integer_product_readouts']+=1
                C['simple_label_and_nonzero_coordinate_checks']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
