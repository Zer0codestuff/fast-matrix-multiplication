#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
import random,json
rng=random.Random(582371)
C=Counter()
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,t):return [[x*t for x in row]for row in A]
def diag(x):return [[x[i]if i==j else F(0)for j in range(len(x))]for i in range(len(x))]
def trace(A):return sum(A[i][i]for i in range(len(A)))
def frob(A):return sum(x*x for row in A for x in row)
def inv(A):
    n=len(A);T=[list(a)+b for a,b in zip(A,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n)if T[i][j]);T[k],T[j]=T[j],T[k];v=T[j][j];T[j]=[x/v for x in T[j]]
        for i in range(n):
            if i!=j:
                t=T[i][j]
                if t:T[i]=[x-t*y for x,y in zip(T[i],T[j])]
    return [a[n:]for a in T]
def rank(A):
    A=[list(a)for a in A]
    if not A:return 0
    z=0
    for j in range(len(A[0])):
        k=next((i for i in range(z,len(A))if A[i][j]),None)
        if k is None:continue
        A[k],A[z]=A[z],A[k];v=A[z][j];A[z]=[x/v for x in A[z]]
        for i in range(z+1,len(A)):
            t=A[i][j]
            if t:A[i]=[x-t*y for x,y in zip(A[i],A[z])]
        z+=1
        if z==len(A):break
    return z
def cols(A):
    J=[]
    for j in range(len(A[0])):
        if rank([[row[k]for k in J+[j]]for row in A])>len(J):J.append(j)
    return J
def rnd(x,q):
    f=x*(1<<q);return F(f.numerator//f.denominator,1<<q)
def bankround(A,q):return [[rnd(x,q)for x in row]for row in A]
def cert(A,I,J):
    t=len(I);N=max(len(A),len(A[0]))
    C0=[[row[j]for j in J]for row in A];R=[A[i]for i in I];W=[[A[i][j]for j in J]for i in I]
    U=inv(W);b=max(int(abs(x)).bit_length()for row in A for x in row)+N.bit_length()+2
    D=1<<(2*t*b);q=2*t*b+2*b+2*N.bit_length()+8
    Uh=bankround(U,q)
    error=frob(mul(mul(C0,sub(Uh,U)),R))
    assert error <= F(1,64*D*D)
    GC=mul(tr(C0),C0);GR=mul(R,tr(R));L=mul(mul(R,tr(A)),C0)
    e=frob(A)+trace(mul(mul(mul(tr(Uh),GC),Uh),GR))-2*trace(mul(Uh,L))
    full=frob(sub(A,mul(mul(C0,Uh),R)))
    assert e==full and e>=0
    accepted=e<=F(1,16*D*D)
    assert accepted==(t==rank(A))
    if accepted:C['exact_correct_rank_certificate']+=1
    else:C['exact_false_rank_rejection']+=1
    if not accepted:
        true=frob(sub(A,mul(mul(C0,U),R)));assert true>=F(1,D*D)
        if true<1:C['subunit_false_rank_rejection']+=1
    return C0,R,W
for it in range(100):
    n=rng.randrange(2,8);m=rng.randrange(2,8);r=rng.randrange(1,min(n,m)+1)
    X=[[F(rng.randrange(-7,8))for j in range(r)]for i in range(m)]
    Y=[[F(rng.randrange(-7,8))for j in range(n)]for i in range(r)]
    A=mul(X,Y);J=cols(A);r=len(J)
    if not r:continue
    for t in range(1,r+1):
        Jt=J[:t];CC=[[row[j]for j in Jt]for row in A];I=cols(tr(CC))
        C0,R,W=cert(A,I,Jt)
        if t==r:
            assert mul(mul(C0,inv(W)),R)==A
            C['literal_cross_factorization']+=1
# Tiny rational Schur error is invisible to an ordinary absolute tolerance.
for k in range(1,31):
    A=[[F((1<<(8*k))+1),F(1)],[F(1),F(0)]]
    cert(A,[0],[0]);cert(A,[0,1],[0,1])

def centered(X,Z,q,u):
    Zh=bankround(Z,q);D=[[int(z*(1<<q))for z in row]for row in Zh];M=1<<u
    small=[[d%M for d in row]for row in D]
    P=mul(X,D);assert all(abs(x)<M//2 for row in P for x in row)
    R=mul([[int(x)%M for x in row]for row in X],small)
    R=[[int(x)%M for x in row]for row in R]
    R=[[x-M if x>M//2 else x for x in row]for row in R]
    assert R==P
    C['centered_lift_cells']+=len(P)*len(P[0])
    C['huge_reduced_coefficients']+=sum(abs(d)>=M for row in D for d in row)
    C['centered_lifts']+=1
    return scale(P,F(1,1<<q))

# Integer short bank with arbitrarily huge inverse coordinate coefficients;
# physically the product is the same known unit frame.
for it in range(75):
    n=rng.randrange(3,10);r=rng.randrange(2,n+1)
    # Rational orthogonal Pythagorean rotations, clear denominators.
    O=eye(n)
    for k in range(n):
        i,j=rng.sample(range(n),2);c,s=F(3,5),F(4,5)
        for row in O:row[i],row[j]=row[i]*c+row[j]*s,-row[i]*s+row[j]*c
    Q=[row[:r]for row in O];den=5**n
    assert mul(tr(Q),Q)==eye(r)
    T=eye(r);big=1<<rng.randrange(80,400)
    for i in range(r-1):
        T[i][i+1]=F(big+2*i+1)
    X=scale(mul(Q,T),den);assert all(x.denominator==1 for row in X for x in row)
    Z=scale(inv(T),F(1,den))
    assert mul(X,Z)==Q
    q=max(int(abs(x)).bit_length()for row in X for x in row)+3*n.bit_length()+38
    Zlift=centered(X,Z,q,q+4)
    assert frob(sub(Zlift,Q))<=F(1,2**60)
    # Literal frame-map witness with thin isometries, wildly graded diagonal.
    E=mul(sub(Zlift,Q),tr(Q))
    assert mul(add(eye(n),E),Q)==Zlift
    D=diag([F(1,1<<(i*120))for i in range(r)])
    H=mul(mul(Q,D),tr(Q));actual=mul(mul(Zlift,D),tr(Zlift))
    assert actual==mul(mul(add(eye(n),E),H),tr(add(eye(n),E)))
    C['exact_lift_backward_witness']+=1
    C['literal_tiny_mode_witness']+=r
# Symmetric selected principal basis, signed core and exact rank.
for it in range(45):
    n=rng.randrange(2,8);r=rng.randrange(1,n+1)
    X=[[F(rng.randrange(-6,7))for j in range(r)]for i in range(n)]
    A=mul(mul(X,diag([F((-1)**i*(i+1))for i in range(r)])),tr(X))
    J=cols(A)
    if not J:continue
    C0,R,W=cert(A,J,J)
    assert mul(mul(C0,inv(W)),tr(C0))==A
    C['symmetric_principal_basis']+=1
assert C['huge_reduced_coefficients']>100 and C['subunit_false_rank_rejection']>=30
print(json.dumps(dict(sorted(C.items())),indent=2))
