#!/usr/bin/env python3
"""Literal exact Gaussian-integer grid simulation; no floating matrix arithmetic."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
import random, json
rng=random.Random(202612252048)
C=Counter()
BITS=240
U=1<<BITS
M=1<<22
JINV=100
JSIGN=28
ZERO=(0,0)
ONE=(U,0)
TOL=F(1,1<<75)

def rn(a,b):
    assert b>0
    q,r=divmod(a,b)
    return q+(2*r>b or (2*r==b and q&1))
def enc(a):
    x=F(a);return rn(x.numerator*U,x.denominator)
def z(a=0,b=0): return (enc(a),enc(b))
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def cj(a): return (a[0],-a[1])
def zmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def mat(n,m,fill=ZERO): return [[fill for _ in range(m)] for _ in range(n)]
def eye(n):
    A=mat(n,n)
    for i in range(n):A[i][i]=ONE
    return A
def adj(A): return [[cj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]
def add(A,B):return [[plus(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def sub(A,B):return [[plus(a,neg(b)) for a,b in zip(x,y)] for x,y in zip(A,B)]
def scl(A,s):
    s=F(s);return [[tuple(rn(x*s.numerator,s.denominator) for x in v) for v in row] for row in A]
def mulraw(A,B):
    assert len(A[0])==len(B)
    out=mat(len(A),len(B[0]))
    for i in range(len(A)):
        for j in range(len(B[0])):
            v=ZERO
            for k in range(len(B)):
                v=plus(v,zmul(A[i][k],B[k][j]));C['exact_complex_scalar_products']+=1
            out[i][j]=v
    return out
def mm(A,B):
    C['rounded_grid_matrix_products']+=1
    return [[(rn(a,U),rn(b,U)) for a,b in row] for row in mulraw(A,B)]
def frob2(A,scale=U):return F(sum(a*a+b*b for row in A for a,b in row),scale*scale)
def assert_small(A,t=TOL):assert frob2(A)<=t*t

def inverse(Y):
    n=len(Y);I=eye(n);X=scl(adj(Y),F(1,M*M))
    for j in range(JINV):
        E=sub(I,mm(Y,X));C['actual_inverse_residual_steps']+=1
        if frob2(E)<=F(1,1<<180):
            # Exact unrounded certificate on both sides, not alleged condition.
            YX=mulraw(Y,X);XY=mulraw(X,Y)
            Ei=mat(n,n)
            for i in range(n):Ei[i][i]=(U*U,0)
            assert frob2(sub(YX,Ei),U*U)<F(1,1<<175)
            assert frob2(sub(XY,Ei),U*U)<F(1,1<<160)
            C['literal_inverse_certificates']+=1
            return X
        X=mm(X,add(I,E))
        assert max(abs(x) for row in X for v in row for x in v)<(1<<32)*U
    raise AssertionError('inverse iteration cap')

def herm(A):
    n=len(A)
    return [[(A[i][i][0],0) if i==j else (A[i][j] if i<j else cj(A[j][i])) for j in range(n)] for i in range(n)]
def block(A,i,j,k,l):return [row[k:l] for row in A[i:j]]
def sqrtgrid(a):
    assert a>0
    v=a*U;r=isqrt(v)
    # midpoint is r+1/2, in numerator units
    return r+int(4*v>(2*r+1)**2)
def chol(H):
    n=len(H)
    if n==1:
        C['positive_grid_cholesky_pivots']+=1
        return [[(sqrtgrid(H[0][0][0]),0)]]
    k=n//2
    L1=chol(block(H,0,k,0,k))
    L21=mm(block(H,k,n,0,k),inverse(adj(L1)))
    D=herm(sub(block(H,k,n,k,n),mm(L21,adj(L21))))
    L2=chol(D)
    L=[row+[ZERO]*(n-k) for row in L1]+[a+b for a,b in zip(L21,L2)]
    assert_small(sub(H,mm(L,adj(L))))
    C['literal_cholesky_reconstructions']+=1
    return L

def qr(Y):
    R=adj(chol(herm(mm(adj(Y),Y))))
    Q=mm(Y,inverse(R))
    assert_small(sub(mm(adj(Q),Q),eye(len(Y))))
    assert_small(sub(mm(Q,R),Y))
    assert all(R[i][j]==ZERO for i in range(len(Y)) for j in range(i))
    C['actual_square_qr_certificates']+=1
    return Q,R

def sign(X):
    X=[row[:] for row in X]
    for _ in range(JSIGN):
        X=scl(add(X,inverse(X)),F(1,2));C['actual_sign_updates']+=1
    assert_small(sub(mm(X,X),eye(len(X))))
    return X

def shifted(A,c,axis):
    n=len(A)
    Z=[row[:] for row in A] if axis==0 else [[(b,-a) for a,b in row] for row in A]
    for i in range(n):Z[i][i]=plus(Z[i][i],z(-c))
    return Z

def split(A,c,axis):
    n=len(A);I=eye(n)
    P=scl(sub(I,sign(shifted(A,c,axis))),F(1,2))
    r=rn(sum(P[i][i][0] for i in range(n)),U)
    assert 0<=r<=n and abs(sum(P[i][i][0] for i in range(n))-r*U)<U//32
    assert_small(sub(mm(P,P),P))
    C['exact_projector_rank_and_idempotence']+=1
    if r in (0,n):return I,r
    # These are fixed small rational test samples, not a probability experiment.
    for _ in range(20):
        O1=[[z(rng.randrange(-3,4),rng.randrange(-3,4)) for j in range(r)] for i in range(n)]
        O2=[[z(rng.randrange(-3,4),rng.randrange(-3,4)) for j in range(n-r)] for i in range(n)]
        Y1=mm(P,O1);Y=[a+b for a,b in zip(Y1,O2)]
        try: Q,R=qr(Y)
        except AssertionError: continue
        Z=mm(mm(adj(Q),A),Q)
        assert_small(block(Z,r,n,0,r),F(1,1<<60))
        C['nontrivial_actual_subdivision_splits']+=1
        return Q,r
    raise AssertionError('fixture full-rank range sample')

def schur(A,h=F(1,256),offs=F(1,65536)):
    n=len(A);S=[r[:] for r in A];V=eye(n)
    lo=-4+offs;hi=4+offs;blocks=[(0,n,lo,hi,lo,hi)]
    depth=2*((8/h).numerator.bit_length()-1)
    for level in range(depth):
        if all(j-i==1 for i,j,*_ in blocks):break
        axis=level%2;Q=eye(n);new=[]
        for i,j,x0,x1,y0,y1 in blocks:
            if j-i==1:new.append((i,j,x0,x1,y0,y1));continue
            c=(x0+x1)/2 if axis==0 else (y0+y1)/2
            Z,r=split(block(S,i,j,i,j),c,axis)
            for a in range(i,j):Q[a][i:j]=Z[a-i]
            if r:
                new.append((i,i+r,x0,c,y0,y1) if axis==0 else (i,i+r,x0,x1,y0,c))
            if r<j-i:
                new.append((i+r,j,c,x1,y0,y1) if axis==0 else (i+r,j,x0,x1,c,y1))
        S=mm(mm(adj(Q),S),Q);V=mm(V,Q)
        for i,j,*_ in new:
            for a in range(j,n):
                for b in range(i,j):
                    assert abs(S[a][b][0])+abs(S[a][b][1])<=U>>55
                    S[a][b]=ZERO;C['literal_masked_lower_entries']+=1
        blocks=new;C['full_subdivision_levels']+=1
    assert all(j-i==1 for i,j,*_ in blocks)
    assert all(S[i][j]==ZERO for i in range(n) for j in range(i))
    # Exact unrounded triple reconstruction and Gram certificates.
    verify_factor(A,V,S,V,F(1,1<<48))
    C['literal_full_schur_outputs']+=1
    return V,S

def verify_factor(A,Q,R,V,t):
    n=len(A)
    triple=mulraw(mulraw(Q,R),adj(V))
    target=[[tuple(U*U*x for x in v) for v in row] for row in A]
    assert frob2(sub(triple,target),U**3)<=t*t
    for W in (Q,V):
        targetI=[[(U*U,0) if i==j else ZERO for j in range(n)] for i in range(n)]
        assert frob2(sub(mulraw(adj(W),W),targetI),U*U)<=t*t
    C['exact_unrounded_factor_and_unitarity_certificates']+=1

# Exactly dyadic elementary shears, so V and V^-1 are constructed without numerical inversion.
def fixture(n,scale=F(1),defective=False):
    V=eye(n);Vi=eye(n)
    for j in range(2*n):
        a=(2*j+1)%n;b=(j+2)%n
        if a==b:b=(b+1)%n
        E=eye(n);Ei=eye(n);v=z(F(1,4) if j%2 else F(-1,4),F(1,8) if j%3 else 0)
        E[a][b]=v;Ei[a][b]=neg(v);V=mm(V,E);Vi=mm(Ei,Vi)
    assert mm(V,Vi)==eye(n)
    T=mat(n,n);T0=mat(n,n)
    for i in range(n):
        T[i][i]=z(scale*F(2*i+1-n,32),scale*F((i%3)-1,32))
        for j in range(i+1,n):T[i][j]=T0[i][j]=z(scale*F(1,64),scale*F((-1)**j,128))
    A=mm(mm(V,T),Vi);A0=mm(mm(V,T0),Vi)
    assert frob2(A)<=1
    return A,A0,[(T[i][i]) for i in range(n)]

for n in (2,3,4,5,6):
    A,A0,labels=fixture(n)
    V,T=schur(A)
    remaining=labels[:]
    for i in range(n):
        j=min(range(len(remaining)),key=lambda j:sum(x*x for x in plus(T[i][i],neg(remaining[j]))))
        assert sum(x*x for x in plus(T[i][i],neg(remaining[j])))<=(U>>45)**2
        remaining.pop(j);C['matched_complex_labels']+=1
    # Defective unperturbed example with literal small regularizing perturbation.
    if n in (2,3):
        assert frob2(sub(A,A0))<F(1,8)**2
        verify_factor(A0,V,T,V,F(1,8));C['defective_original_backward_controls']+=1

for n in (2,3,4):
    X,_,labels=fixture(n,F(1,4));L=32
    # Original B has exact kernel. Finite fixture perturbation uses dyadic positive shifts.
    B=mat(n,n);Bp=mat(n,n)
    for i in range(n):
        B[i][i]=z(F(1,16) if i%2 else 0);Bp[i][i]=plus(B[i][i],z(F(1,32)))
        if i+1<n:B[i][i+1]=Bp[i][i+1]=z(0,F(1,128))
    A=scl(mm(Bp,X),L);assert frob2(A)<=1
    Cp=scl(mm(inverse(Bp),A),F(1,L))
    assert_small(sub(Cp,X))
    V,T=schur(Cp,F(1,1024),F(1,65536))
    Q,S=qr(mm(Bp,V));R=scl(mm(S,T),L)
    assert all(R[i][j]==ZERO and S[i][j]==ZERO for i in range(n) for j in range(i))
    verify_factor(A,Q,R,V,F(1,1<<44));verify_factor(Bp,Q,S,V,F(1,1<<44));verify_factor(B,Q,S,V,F(1,8))
    C['actual_singular_original_qz_outputs']+=1

print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
