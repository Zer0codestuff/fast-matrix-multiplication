#!/usr/bin/env python3
"""Exact finite controls for the arbitrary-condition GPTQ companion."""
from fractions import Fraction as F
from collections import Counter
import math
import random
import json

rng=random.Random(2612261541);counts=Counter()

def mat(rows):return tuple(tuple(F(x) for x in r) for r in rows)
def eye(n):return mat([[int(i==j) for j in range(n)] for i in range(n)])
def diag(v):return mat([[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))])
def T(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(sum((x*y for x,y in zip(r,c)),F(0)) for c in T(B)) for r in A)
def sub(A,B):return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(A,B))
def scale(c,A):return tuple(tuple(c*x for x in r) for r in A)
def block(A,rows,cols):return tuple(tuple(A[i][j] for j in cols) for i in rows)
def house(v):
    n=len(v);d=sum(x*x for x in v)
    return sub(eye(n),tuple(tuple(F(2)*x*y/d for y in v) for x in v))
def invert(A):
    n=len(A);B=[list(r)+list(e) for r,e in zip(A,eye(n))];det=F(1)
    for j in range(n):
        k=next(k for k in range(j,n) if B[k][j])
        if k!=j:B[k],B[j]=B[j],B[k];det=-det
        d=B[j][j];det*=d;B[j]=[x/d for x in B[j]]
        for k in range(n):
            if k!=j:
                z=B[k][j];B[k]=[x-z*y for x,y in zip(B[k],B[j])]
    Inv=tuple(tuple(r[n:]) for r in B);assert mm(A,Inv)==eye(n)
    return det,Inv
def rank(A):
    B=[list(r) for r in A];n=len(B);k=0
    for j in range(len(B[0])):
        i=next((i for i in range(k,n) if B[i][j]),None)
        if i is None:continue
        B[k],B[i]=B[i],B[k];z=B[k][j];B[k]=[x/z for x in B[k]]
        for i in range(k+1,n):
            x=B[i][j];B[i]=[a-x*b for a,b in zip(B[i],B[k])]
        k+=1
        if k==n:break
    return k

# Actual conditional Schur multiplicities at huge rational condition.
for n in (8,9,10,12,16):
    for power in (1,8,32,64,128):
        a=F(1,2**power);r=n//2
        R=eye(n)
        for _ in range(2):
            v=tuple(F(rng.randint(1,4)) for i in range(n));R=mm(R,house(v))
        assert mm(R,T(R))==eye(n)
        A=mm(mm(T(R),diag([a]*r+[F(1)]*(n-r))),R);Ai=invert(A)[1]
        for j in range(n//4+1):
            C=range(j,n);P=range(j);m=n-j
            if j:
                S=sub(block(A,C,C),mm(mm(block(A,C,P),invert(block(A,P,P))[1]),block(A,P,C)))
            else:S=A
            Si=invert(S)[1]
            assert Si==block(Ai,C,C)
            assert m-rank(sub(S,scale(a,eye(m))))>=r-j
            assert m-rank(sub(S,eye(m)))>=n-r-j
            counts['wide_condition_exact_inverse_cells']+=m*m
            counts['wide_condition_retained_multiplicities']+=2

# Beta tail normalization bound, integer-shape special cases integrated exactly:
# int_0^z t^(alpha-1)(1-t)^(beta-1) dt.
for alpha in range(2,15):
    for beta in range(2,15):
        B=F(math.factorial(alpha-1)*math.factorial(beta-1),math.factorial(alpha+beta-1))
        assert B>=F(1,2**(3*(alpha+beta)+2))
        for q in (4,8,32,64,128):
            z=F(1,2**q)
            integ=sum(F((-1)**j*math.comb(beta-1,j),alpha+j)*z**(alpha+j) for j in range(beta))
            assert 0<integ<=z**alpha/alpha
            assert 0<integ/B<=z**alpha/(alpha*B)
            counts['exact_integer_beta_tail_bounds']+=1

# GM cancellation with rational high-condition spectra pairs lambda_i*lambda_j=g².
for m in range(2,19):
    for p0 in (1,4,16,32,64):
        g=F(1,2**p0);a=g*g;kappa=1/a
        for case in range(4):
            lams=[]
            for j in range(m//2):
                k=rng.randint(0,p0)
                lams.extend([g*2**k,g/F(2**k)])
            if m%2:lams.append(g)
            assert math.prod(lams)==g**m and all(a<=li<=1 for li in lams)
            AMdiff=sum(lams)-m*g
            HMdiff=m-g*sum(1/li for li in lams)
            if AMdiff==0:continue
            u=AMdiff/(AMdiff-HMdiff);assert 0<=u<=1
            w=[1-u+u/li for li in lams]
            alpha=[wi*(li-g) for wi,li in zip(w,lams)]
            assert sum(alpha)==0 and all(1<=wi<=kappa for wi in w)
            counts['wide_condition_exact_tilts']+=1
            pos=max(range(m),key=lambda j:alpha[j]);neg=min(range(m),key=lambda j:alpha[j])
            A=sum(x for x in alpha if x>0);b=alpha[pos];c=-alpha[neg]
            assert A/m<=b<=A and A/m<=c<=A and b<=kappa and c<=kappa
            for _ in range(8):
                t=[F(rng.randint(2,8),4) for j in range(m)]
                E=sum(alpha[j]*t[j] for j in range(m) if j not in (pos,neg))
                assert abs(E)<=2*A
                eta=F(1,2**rng.randint(2,120))
                width=min(F(1),eta*m/(2*kappa*kappa))
                assert width>=eta/kappa**2
                if E>=0:
                    t[pos]=F(rng.randint(4,8),4);root=(E+b*t[pos])/c
                    assert 0<=root<=4*m
                    t[neg]=root+width*F(rng.randint(0,8),8)
                else:
                    t[neg]=F(rng.randint(4,8),4);root=(-E+c*t[neg])/b
                    assert 0<=root<=4*m
                    t[pos]=root+width*F(rng.randint(0,8),8)
                den=sum(wi*ti for wi,ti in zip(w,t))
                out=sum(wi*li*ti for wi,li,ti in zip(w,lams,t))/den
                assert den>=F(m,2)
                assert abs(out/g-1)<=eta
                counts['wide_condition_literal_rayleigh_cancellations']+=1

# Symbolic binary exponent checks of the probability/covering ledger using
# integer bounds, no floating point approximations to log kappa or eps.
for n in (2,4,8,16,64,256,1024,2**16):
    for p in (1,2,16,64,128,1024,2**16):
        for q in (1,8,32,128,1024,2**16):
            # eta=2^(-c-ceil(q/2)-ceil(log2(ceil(log2(2n)))))
            le=5+(q+1)//2+n.bit_length().bit_length()
            # product over m of <= const*m*p condition exponents
            prob_exponent=20*p*(n*(n+1)//2-1)+(n-1)*le
            assert prob_exponent<=50*(n*n*p+n*q)
            # log2 net size <= (n(n+1)/2)*(C+2p+q)
            cover_log=(n*(n+1)//2)*(10+2*p+q)
            description=prob_exponent+cover_log.bit_length()+2
            assert description<=60*(n*n*p+n*q)
            counts['exact_condition_accuracy_bit_ledgers']+=1

print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))
