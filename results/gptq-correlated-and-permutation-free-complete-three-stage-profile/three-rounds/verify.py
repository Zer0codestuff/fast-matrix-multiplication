#!/usr/bin/env python3
"""Exact finite controls for the sign-only three-stage theorem."""
from fractions import Fraction as F
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import json
import math
import random

rng=random.Random(2612261510)
counts=Counter()

def mat(rows):return tuple(tuple(F(x) for x in row) for row in rows)
def eye(n):return mat([[int(i==j) for j in range(n)] for i in range(n)])
def T(A):return tuple(zip(*A))
@lru_cache(maxsize=12000)
def mm(A,B):return tuple(tuple(sum((x*y for x,y in zip(r,c)),F(0)) for c in T(B)) for r in A)
def add(A,B):return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))
def scale(c,A):return tuple(tuple(c*x for x in r) for r in A)
def tr(A):return sum(A[i][i] for i in range(len(A)))
def cent(A):return add(A,scale(-tr(A)/len(A),eye(len(A))))
def diag(vals):return mat([[vals[i] if i==j else 0 for j in range(len(vals))] for i in range(len(vals))])
def dd(A,s):return tuple(tuple(s[i]*s[j]*x for j,x in enumerate(r)) for i,r in enumerate(A))
def conj(H,A):return mm(mm(T(H),A),H)
def mv(A,v):return tuple(sum(x*y for x,y in zip(r,v)) for r in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def entry(A,v,w):return dot(v,mv(A,w))
def col(A,i):return tuple(row[i] for row in A)
def power(A,d):
    B=eye(len(A))
    for _ in range(d):B=mm(B,A)
    return B
def detinv(A):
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
def wh(n):
    assert math.isqrt(n)**2==n
    return mat([[F((-1)**((i&j).bit_count()),math.isqrt(n)) for j in range(n)] for i in range(n)])
def wh_conj_int(A):
    n=len(A);H=mat([[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)])
    return scale(F(1,n),mm(mm(H,A),H))
def outer(v,w):return tuple(tuple(x*y for y in w) for x in v)
def house(v):return add(eye(len(v)),scale(-F(2,dot(v,v)),outer(v,v)))
def diagpart(A):return diag([A[i][i] for i in range(len(A))])
def off(A):return add(A,scale(-1,diagpart(A)))
def scaled_mat(A):
    den=math.lcm(*(x.denominator for r in A for x in r))
    return tuple(tuple(int(x*den) for x in r) for r in A),den
def scaled_vec(v):
    den=math.lcm(*(x.denominator for x in v));return tuple(int(x*den) for x in v),den
@lru_cache(maxsize=None)
def partitions(n):
    if n==0:return ((),)
    if n==1:return ((0,),)
    return tuple(p+(i,) for p in partitions(n-1) for i in range(max(p)+2))
def even(p):return all(v%2==0 for v in Counter(p).values())

n=4;H=wh(n);signs=list(product((-1,1),repeat=n))
assert mm(H,T(H))==eye(n)
O=house((1,2,3,4))
Sigma=mm(mm(O,diag([F(1,8),F(3,8),F(5,8),F(1)])),T(O))

# Exact two-stage conditional Fourier expectation for genuine power matrices
# and literal preservation of powers under conjugation.
for d in range(1,5):
    raw=power(Sigma,d)
    expected=conj(H,diagpart(raw))
    mean=scale(F(1,len(signs)),tuple(tuple(sum(conj(H,dd(raw,s))[i][j] for s in signs) for j in range(n)) for i in range(n)))
    assert mean==expected
    counts['first_stage_actual_fourier_mean_cells']+=n*n
    for s1 in signs[::3]:
        X1=conj(H,dd(Sigma,s1));A=power(X1,d)
        assert A==conj(H,dd(raw,s1))
        exp=conj(H,diagpart(A))
        mean=scale(F(1,len(signs)),tuple(tuple(sum(conj(H,dd(A,s))[i][j] for s in signs) for j in range(n)) for i in range(n)))
        assert exp==mean
        for i in range(n):
            assert mean[i][i]==tr(raw)/n
        for s2 in signs[::5]:
            X2=conj(H,dd(X1,s2))
            assert power(X2,d)==conj(H,dd(A,s2))
            counts['literal_second_stage_power_cells']+=n*n
        counts['second_stage_actual_fourier_mean_cells']+=n*n

# Word (3) and its h-th moment with shared D, no independent copies.
def literal_Z(A,C,u,z,s):
    W=dd(A[0],s)
    for j,B in enumerate(C):
        W=mm(mm(W,B),dd(A[j+1],s))
    return entry(W,u,z)
def parity_control(A,C,u,z,h):
    ell=len(A);n=len(u)
    Ai=[];Ci=[];den=1
    for M in A:
        I,d=scaled_mat(M);Ai.append(I);den*=d
    for M in C:
        I,d=scaled_mat(M);Ci.append(I);den*=d
    ui,du=scaled_vec(u);zi,dz=scaled_vec(z);den=(den*du*dz)**h
    def acprod(idx):
        val=1
        for p in range(h):
            o=2*ell*p
            val*=ui[idx[o]]*zi[idx[o+2*ell-1]]
            for j in range(ell):val*=Ai[j][idx[o+2*j]][idx[o+2*j+1]]
            for j in range(ell-1):val*=Ci[j][idx[o+2*j+1]][idx[o+2*j+2]]
        return val
    def remprod(idx):
        val=1
        for p in range(h):
            o=2*ell*p
            val*=ui[idx[o]]*zi[idx[o+2*ell-1]]
            for j in range(ell-1):val*=Ci[j][idx[o+2*j+1]][idx[o+2*j+2]]
        return val
    normsq=(sum(x*x for x in ui)*sum(x*x for x in zi)*math.prod(sum(x*x for r in C for x in r) for C in Ci))**h
    total=0;m=2*ell*h
    for p in partitions(m):
        k=max(p)+1
        if k>n or not even(p):continue
        part=sum(acprod(tuple(a[j] for j in p)) for a in permutations(range(n),k))
        total+=part
        isolated=any(p[2*ell*b+2*j+1]==p[2*ell*b+2*j+2] and p.count(p[2*ell*b+2*j+1])==2 for b in range(h) for j in range(ell-1))
        if isolated:
            assert part==0
            counts['literal_zero_diagonal_isolated_loops']+=1
        else:
            ss=sum(abs(remprod(tuple(a[j] for j in p))) for a in product(range(n),repeat=k))
            assert ss**2<=normsq
            counts['endpoint_holder_partitions']+=1
        counts['even_parity_partitions']+=1
    actual=sum(literal_Z(A,C,u,z,s)**h for s in signs)/len(signs)
    assert actual==F(total,den)
    counts['actual_shared_sign_moment_cells']+=len(signs)
    counts['exact_parity_moment_contractions']+=1

for case in range(10):
    s1=signs[rng.randrange(len(signs))];s2=signs[rng.randrange(len(signs))]
    X=conj(H,dd(conj(H,dd(Sigma,s1)),s2))
    k=2+case%3
    subset=tuple(sorted(rng.sample(range(n),k)))
    P=diag([int(i in subset) for i in range(n)])
    C=mm(mm(H,cent(P)),T(H))
    assert all(C[i][i]==0 for i in range(n))
    counts['literal_coordinate_zero_diagonals']+=n
    ev=tuple(F(int(i==subset[0])) for i in range(n))
    ew=tuple(F(3,5) if i==subset[0] else F(4,5) if i==subset[1] else F(0) for i in range(n))
    u=mv(H,ev);z=mv(H,ew)
    assert dot(u,u)==dot(z,z)==1
    parity_control([cent(X),cent(power(X,2))],[C],u,z,2)
    if case<4:
        parity_control([cent(X)],[],u,z,4)

# Literal arbitrary projection, trailing fourth sign, and telescoping to
# zero-diagonal factors. Use exact dense rational projection and its own
# deterministic unit probes.
for k in range(1,n+1):
    P=mm(mm(O,diag([int(i<k) for i in range(n)])),T(O))
    Q=cent(P)
    mean=tuple(tuple(sum(mm(mm(H,dd(Q,s)),T(H))[i][j] for s in signs)/len(signs) for j in range(n)) for i in range(n))
    assert all(mean[i][i]==0 for i in range(n))
    counts['arbitrary_projection_trailing_sign_mean_diagonals']+=n
    v=col(O,0);w=col(O,k-1)
    assert mv(P,v)==v and mv(P,w)==w
    for s4 in signs[::2]:
        C=mm(mm(H,dd(Q,s4)),T(H));C0=off(C);E=diagpart(C)
        u=mv(H,tuple(s*x for s,x in zip(s4,v)));z=mv(H,tuple(s*x for s,x in zip(s4,w)))
        assert dot(u,u)==dot(z,z)==1
        X=conj(H,dd(conj(H,dd(Sigma,signs[rng.randrange(16)])),signs[rng.randrange(16)]))
        A=[cent(X),cent(power(X,2)),cent(power(X,3))]
        for s3 in signs[::3]:
            actual=literal_Z(A,[C,C],u,z,s3)
            replaced=literal_Z(A,[C0,C0],u,z,s3)
            diff=literal_Z(A,[E,C],u,z,s3)+literal_Z(A,[C0,E],u,z,s3)
            assert actual-replaced==diff
            counts['literal_trailing_sign_telescopes']+=1
        if k==2 and s4 in signs[::8]:
            parity_control(A[:2],[C0],u,z,2)

# Three stopped stages and actual determinant-ratio pivots, on ordinary
# fixed coordinate order. Signs appended after the final transform change
# neither determinants nor inverse diagonals.
for case in range(40):
    ss=[signs[rng.randrange(16)] for j in range(4)]
    X=Sigma
    for s in ss[:3]:X=conj(H,dd(X,s))
    X4=dd(X,ss[3]);before=F(1)
    for k in range(1,n+1):
        B=tuple(tuple(r[:k]) for r in X[:k]);B4=tuple(tuple(r[:k]) for r in X4[:k])
        d,I=detinv(B);d4,I4=detinv(B4)
        assert d==d4 and I[-1][-1]==I4[-1][-1]
        assert d/before==1/I[-1][-1]
        before=d
        counts['actual_three_round_pivot_cells']+=1

# Sharp lower controls on actual dyadic Sylvester matrices n=4,16.
for n in (4,16):
    m=n//2;H=wh(n);a=F(5,8);b=F(3,8)
    Sigma=diag([F(1)]*m+[F(1,4)]*m)
    for case in range(12):
        s1=tuple(rng.choice((-1,1)) for _ in range(n))
        s2=tuple(rng.choice((-1,1)) for _ in range(n))
        X=conj(H,dd(Sigma,s1))
        expect=mat([[a*int(i==j)+b*int((i^j)==m) for j in range(n)] for i in range(n)])
        assert X==expect
        counts['literal_first_round_obstruction_cells']+=n*n
        Y=conj(H,dd(X,s2))
        C=diag([s2[i]*s2[i+m] for i in range(m)])
        W=wh_conj_int(C)
        expect=mat([[a*int(i==j)+(b if i<m else -b)*W[i%m][j%m] if i//m==j//m else 0 for j in range(n)] for i in range(n)])
        assert Y==expect
        B=tuple(tuple(r[:m]) for r in Y[:m])
        d,I=detinv(B)
        assert d==math.prod(F(1) if s2[i]*s2[i+m]==1 else F(1,4) for i in range(m))
        assert tr(power(add(B,scale(-a,eye(m))),2))/m==b*b
        counts['literal_second_round_obstruction_cells']+=n*n
        counts['literal_two_round_det_variance']+=1

print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))
