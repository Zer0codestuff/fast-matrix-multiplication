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

RNG=random.Random(1623)
for n in range(3,14):
    allpairs=list(itertools.combinations(range(n),2))
    for j in range(8):
        edges={e for e in allpairs if RNG.randrange(8)<j}
        q=len(edges); deg=[sum(i in e for e in edges) for i in range(n)]
        T=[i for i in range(n) if F(deg[i])<=F(4*q,n)]; t=len(T)
        D=1+(4*q)//n; H=[[F(i==j or tuple(sorted((i,j))) in edges) for j in T] for i in T]
        I=eye(t); H2=mul(H,H); Q=scale(I,D)
        check('physical_low_degree_subset',2*t>=n and max(map(sum,H))<=D and max(H2[i][i] for i in range(t))<=D)
        steps=(D-1).bit_length()
        for h in range(steps):
            Z=scale(add(Q,mul(H2,inv(Q))),F(1,2))
            check('actual_newton_positive_commuting_upper',psd(Z,True) and mul(Z,H)==mul(H,Z) and psd(sub(mul(Z,Z),H2)))
            check('actual_newton_error_proxy',psd(sub(Q,Z)) and psd(sub(Q,H)) and psd(add(Q,H)))
            Q=Z
        s=math.isqrt(D)+(math.isqrt(D)**2<D); C=1+s
        J=[[F(1)]*t for _ in range(t)]
        M=scale(add(J,scale(sub(Q,H),F(1,2))),F(1,C))
        N=scale(add(Q,H),F(1,2*C))
        check('literal_completion_psd_diagonal',psd(M) and psd(N) and all(0<=M[i][i]==N[i][i]<=1 for i in range(t)))
        A=eye(n); B=eye(n)
        for ia,i in enumerate(T):
            for ja,k in enumerate(T):
                if i!=k:
                    A[i][k]=M[ia][ja]/2
                    B[i][k]=N[ia][ja]/2
        check('actual_unit_diagonal_spd',all(A[i][i]==B[i][i]==1 for i in range(n)) and psd(sub(A,scale(eye(n),F(1,2)))) and psd(sub(B,scale(eye(n),F(1,2)))))
        check('actual_query_transcript_collision',all(A[i][j]==B[i][j] for i,j in edges))
        check('literal_difference',all(A[i][k]-B[i][k]==(J[ia][ja]-H[ia][ja])/(2*C) for ia,i in enumerate(T) for ja,k in enumerate(T)))
        # Spectral bound using actual Rayleigh vector and exact PSD upper.
        one=[F(i in T) for i in range(n)]
        ara=sum(one[i]*A[i][j]*one[j] for i in range(n) for j in range(n))/t
        bup=1+(D+F(1,2))/(2*C)
        check('actual_spectral_witness',ara>=F(1,2)+F(t,2*C) and psd(sub(scale(eye(n),bup),B)))
        check('literal_gap_bound',ara-bup>=F(t-D-F(1,2),2*C)-F(1,2))
for n in [128,257,1000,65536,2**28,2**40]:
    for eps in [F(1,n),F(1,128),F(1,512),F(1,4096)]:
        if eps*n<1 or eps>F(1,128):continue
        q=max(0,ceil(F(1,2**24)*min(n*n,n/eps**2))-1)
        D=1+4*q//n; C=1+math.isqrt(D)+(math.isqrt(D)**2<D)
        check('saturated_constant_margin',q<F(1,2**24)*min(n*n,n/eps**2) and F(n,2)-D-F(1,2)>F(n,3) and F(n,6*C)>6*eps*n)
print(json.dumps(dict(sorted(count.items())),indent=2))
