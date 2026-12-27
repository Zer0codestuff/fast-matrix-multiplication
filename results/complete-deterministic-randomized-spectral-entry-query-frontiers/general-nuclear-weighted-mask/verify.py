#!/usr/bin/env python3
"""Exact rational finite controls for the accompanying proof."""
from fractions import Fraction as F
from collections import Counter
import itertools, json, math, random
count=Counter()
def check(label,test):
    assert test,label
    count[label]+=1
def zeros(n,m=None): return [[F(0)]*(n if m is None else m) for _ in range(n)]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c): return [[c*x for x in r] for r in a]
def sub(a,b): return add(a,scale(b,-1))
def trans(a): return list(map(list,zip(*a)))
def mul(a,b):
    bt=trans(b)
    return [[sum((x*y for x,y in zip(r,s)),F(0)) for s in bt] for r in a]
def outer(x): return [[a*b for b in x] for a in x]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def diag(x): return [[a if i==j else F(0) for j in range(len(x))] for i,a in enumerate(x)]
def inv(a):
    n=len(a); b=[list(r)+s for r,s in zip(a,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n) if b[i][j])
        b[j],b[k]=b[k],b[j]
        p=b[j][j]; b[j]=[v/p for v in b[j]]
        for k in range(n):
            if k!=j and b[k][j]:
                p=b[k][j]; b[k]=[x-p*y for x,y in zip(b[k],b[j])]
    return [r[n:] for r in b]
def psd(a,strict=False):
    a=[r[:] for r in a]
    while a:
        t=a[0][0]
        if t<0 or (strict and t==0): return False
        if not t:
            if any(a[0][1:]): return False
            a=[r[1:] for r in a[1:]]
        else:
            a=[[a[i][j]-a[i][0]*a[0][j]/t for j in range(1,len(a))] for i in range(1,len(a))]
    return True
def cov(xs,ws):
    a=zeros(len(xs[0]))
    for x,w in zip(xs,ws): a=add(a,scale(outer(x),w))
    return a
def ceil(x): return -(-x.numerator//x.denominator)
def inner(a,b): return tr(mul(a,b))
def dyadic_between(lo,hi):
    d=1
    while True:
        k=(lo*d).__floor__()+1
        if F(k,d)<hi: return F(k,d)
        d*=2

RNG=random.Random(1625)
def unit(n):
    z=[F(RNG.randrange(-4,5),RNG.randrange(1,6)) for _ in range(n-1)]
    s=sum(x*x for x in z)
    return [(1-s)/(1+s)]+[2*x/(1+s) for x in z]
def schur(a,b):return [[x*y for x,y in zip(r,s)] for r,s in zip(a,b)]
def dot(a,b):return sum(x*y for r,s in zip(a,b) for x,y in zip(r,s))
for n in range(3,11):
    I=eye(n); J=[[F(1)]*n for _ in range(n)]; KL=sub(scale(I,n),J)
    for it in range(8):
        K=zeros(n)
        for i,j in itertools.combinations(range(n),2):
            w=F(0) if (i,j)==(0,1) and it%2 else F(1)+F(RNG.randrange(-2,3),20)
            K[i][i]+=w;K[j][j]+=w;K[i][j]-=w;K[j][i]-=w
        diff=sub(K,KL); delta0=max(sum(abs(x) for x in r) for r in diff)/n+F(1,1000)
        check('physical_weighted_laplacian_comparisons',psd(sub(K,scale(KL,1-delta0))) and psd(sub(scale(KL,1+delta0),K)))
        S=sub(scale(I,n),scale(K,1/(1+delta0))); E=sub(J,S); delta=2*delta0
        check('literal_nonnegative_mask',all(x>=0 for r in S for x in r) and all(S[i][i]>=1 for i in range(n)))
        check('actual_mask_op_bound',psd(add(scale(I,delta*n),E)) and psd(sub(scale(I,delta*n),E)))
        if it%2:check('actual_sparse_mask_zero',S[0][1]==0 and S[1][0]==0)
        for L in [F(1,50),F(1,8),F(1,2),F(1)]:
            x=unit(n); y=unit(n)
            u=list(map(abs,x)); v=list(map(abs,y))
            z=mul([[l] for l in u],[v]); B0=[[min(p,L*L/p) if p else F(0) for p in r] for r in z]
            R=sub(z,B0); W=mul([[l] for l in x],[y])
            B=[[b*(1 if w>=0 else -1) for w,b in zip(wr,br)] for wr,br in zip(W,B0)]
            check('literal_fourier_tail_piecewise',all(r>=0 and r<=p*p/L for rr,pp in zip(R,z) for r,p in zip(rr,pp)) and sum(map(sum,R))<=1/L)
            check('actual_phase_tail',all(abs(w-b)==r for wr,br,rr in zip(W,B,R) for w,b,r in zip(wr,br,rr)))
            ET=schur(E,B)
            check('actual_schur_kernel_op_bound',psd(sub(scale(I,(L*delta*n)**2),mul(trans(ET),ET))))
            check('actual_nonnegative_tail_duality',dot(add(J,S),R)<=2/L+delta*n*(1+L*n))
            # Known exact nuclear norm: signed orthogonal Householder matrices
            # times a rational diagonal, with entries bounded by one.
            X=unit(n);Y=unit(n)
            U=sub(I,scale(outer(X),2));V=sub(I,scale(outer(Y),2))
            sig=[F(RNG.randrange(0,6),5) for j in range(n)]
            A=mul(mul(U,diag(sig)),V); ns=sum(sig)
            check('literal_known_singular_values',mul(U,U)==I and mul(V,V)==I and all(abs(a)<=1 for row in A for a in row))
            ac=schur(E,A); bound=L*delta*n*ns+2/L+delta*n*(1+L*n)
            check('actual_sparse_output_spectral_inequality',psd(sub(scale(I,bound**2),mul(trans(ac),ac))))
            check('actual_pairing_retained',abs(dot(A,ET))<=L*delta*n*ns)
            check('actual_pairing_discarded',abs(dot(A,schur(E,sub(W,B))))<=dot(add(J,S),R))
for n in [1,8,128,10000,2**30]:
    for eps in [F(1,8),F(1,21),F(1,1024)]:
        L=8/(eps*n); delta=eps*eps/64
        for ns in [F(0),F(n,2),F(n),F(2*n),F(n*n)]:
            check('exact_final_parameter_ledger',L*delta*n*ns+2/L+delta*n*(1+L*n)<=eps*max(n,ns))
print(json.dumps(dict(sorted(count.items())),indent=2))
