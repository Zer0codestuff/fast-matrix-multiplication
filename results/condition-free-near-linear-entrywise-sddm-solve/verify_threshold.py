#!/usr/bin/env python3
"""Exact finite controls: compact downward rounding, pushes, spectral gauge, and bounded-cover scale elimination."""
from fractions import Fraction as F
from collections import Counter
import random,json
rng=random.Random(1442695040888963407);C=Counter()
def p2(e): return F(2)**e
def flog(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e):e-=1
    assert p2(e)<=x<p2(e+1)
    return e
def cp2(x):
    e=flog(x)
    return p2(e if x==p2(e) else e+1)
def rd(x,p):
    x=F(x)
    assert x>=0
    if not x:return x
    g=p2(flog(x)-p+1)
    y=(x//g)*g
    assert (1-p2(1-p))*x<=y<=x
    return y
def ceil(x):return -((-x)//1)
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def mv(A,x):return [sum((a*b for a,b in zip(row,x)),F(0)) for row in A]
def solve(A,b):
    if not b:return []
    n=len(A);T=[list(r)+[v] for r,v in zip(A,b)]
    for j in range(n):
        k=next(k for k in range(j,n) if T[k][j])
        T[j],T[k]=T[k],T[j]
        for i in range(j+1,n):
            if T[i][j]:
                q=T[i][j]/T[j][j]
                for k in range(j+1,n+1):T[i][k]-=q*T[j][k]
                T[i][j]=F(0)
    x=[F(0)]*n
    for i in range(n-1,-1,-1):
        x[i]=(T[i][n]-sum((T[i][j]*x[j] for j in range(i+1,n)),F(0)))/T[i][i]
    assert mv(A,x)==list(b)
    return x
def inv(A):
    n=len(A)
    cols=[solve(A,[F(i==j) for i in range(n)]) for j in range(n)]
    return [list(row) for row in zip(*cols)]
def sub(A,S):return [[A[i][j] for j in S] for i in S]
def lin(P):return [[F(i==j)-p for j,p in enumerate(row)] for i,row in enumerate(P)]

def push(P,b,g,epsilon,p=48):
    n=len(P)
    assert max(map(sum,P))<=1-g
    A=lin(P);G=inv(A);x=mv(G,b)
    # First-hit multiplicative bound on every entry.
    for i in range(n):
        for j in range(n):
            for k in range(n):
                assert G[i][k]*G[k][j]<=G[k][k]*G[i][j]
                C['green_first_hit_inequalities']+=1
    d=epsilon*g*g/(64*n)
    R=[rd(v,p) for v in b]
    phat=[[rd(a,p) for a in row] for row in P]
    active=set(range(n));fp=[None]*n
    Y=[F(0)]*n;Yround=Y[:]; frozen=[F(0)]*n
    counts=[0]*n
    while active:
        M=max(R[i] for i in active)
        rem={i for i in active if fp[i] is not None and d*fp[i]>=M}
        if rem:
            for i in rem:frozen[i]=R[i]
            active-=rem;continue
        if M==0:break
        phase_count=[0]*n
        while active:
            i=min(active,key=lambda i:(-R[i],i))
            if R[i]<M/2:break
            v=R[i];R[i]=F(0)
            if fp[i] is None:fp[i]=v
            Y[i]+=v;Yround[i]=rd(Yround[i]+v,p);counts[i]+=1;phase_count[i]+=1
            for j in range(n):
                if j in active:R[j]=rd(R[j]+rd(phat[j][i]*v,p),p)
                else:frozen[j]+=P[j][i]*v
            assert all(a<=b for a,b in zip(Y,x))
        assert max(phase_count)<=2/g
        C['literal_push_phases']+=1
    C['literal_pushes']+=sum(counts)
    bound=(2/g)*(7+(-flog(d)))
    assert max(counts)<=bound
    residual=[a-c for a,c in zip(b,mv(A,Y))]
    unp=[R[i] if i in active else frozen[i] for i in range(n)]
    assert all(0<=u<=r for u,r in zip(unp,residual))
    for i in range(n):
        assert unp[i]<=d*Y[i]/g
    assert all((1-epsilon)*v<=a<=v for a,v in zip(Yround,x))
    C['push_exact_relative_coordinates']+=n
    return Yround

for rep in range(45):
    n=rng.randrange(2,8);g=F(1,4)
    P=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if rng.randrange(3)==0:P[i][j]=rng.randrange(1,4)*p2(-rng.randrange(5,350))/n
    b=[F(0) if rng.randrange(4)==0 else rng.randrange(1,5)*p2(rng.randrange(-1300,1100)) for _ in range(n)]
    push(P,b,g,F(1,64),80)
# A genuine high row-sum normalized system, symmetric original W, low-degree leaves have no killing.
for rep in range(8):
    n=rng.randrange(3,8)
    W=[[F(0)]*n for _ in range(n)]
    D=[F(0)]*n
    for j in range(1,n):
        W[0][j]=W[j][0]=p2(-rng.randrange(10,400))
        D[j]=W[0][j]
    D[0]=4*sum(W[0])
    P=[[W[i][j]/D[i] for j in range(n)] for i in range(n)]
    h=[p2(-(flog(d)//2)) for d in D]
    Q=[[P[i][j]*h[j]/h[i] for j in range(n)] for i in range(n)]
    c=F(7,8);v=[F(1)]*n
    for _ in range(40):
        v=[rd(F(1)+sum(rd(q*z/c,80) for q,z in zip(row,v)),80) for row in Q]
    R=[[Q[i][j]*v[j]/v[i] for j in range(n)] for i in range(n)]
    assert max(map(sum,R))<=F(7,8)
    C['certified_spectral_gauges']+=n
    b=[p2(rng.randrange(-1100,1100)) if rng.randrange(3)==0 else F(0) for _ in range(n)]
    rhs=[b[i]/D[i]/h[i]/v[i] for i in range(n)]
    Y=push(R,rhs,F(1,8),F(1,64),80)
    transformed=[Y[i]*h[i]*v[i] for i in range(n)]
    actual=solve([[D[i]*F(i==j)-W[i][j] for j in range(n)] for i in range(n)],b)
    assert all((1-F(1,64))*x<=y<=x for y,x in zip(transformed,actual))
    C['gauge_relative_coordinates']+=n

def cover_solver(L,b,eps=F(1,32)):
    n=len(L)
    assert max(L[i][i] for i in range(n))<=1
    G=inv(L);x=mv(G,b)
    assert all(v>=0 for row in G for v in row)
    K=cp2(max(F(1),max(map(sum,G))))
    e=eps/(4096*n);q=int(cp2(2**16*n**3*K*K/e))
    A0=[[F(ceil(q*L[i][j])+(n if i==j else 0)) for j in range(n)] for i in range(n)]
    L0=[[a/q for a in row] for row in A0]
    G0=inv(A0)
    assert all(L0[i][j]>=L[i][j] and G[i][j]>=q*G0[i][j] for i in range(n) for j in range(n))
    # A finite cover: singleton inner, outer exact Green threshold.
    eta=e/(2**20*q*n**4*K*K)
    W=[{j for j in range(n) if G0[i][j]>=eta} for i in range(n)]
    assert all(i in W[i] for i in range(n))
    theta=e/(128*n*K)
    grid=cp2(theta/16)
    p=flog(cp2(2**32*n*K/eps))+4
    beta=[rd(v,p) for v in b]
    S=set(range(n));Y=[F(0)]*n;previous=None;first=[None]*n
    appearances=Counter()
    stage=0
    while S:
        stage+=1
        zmax=max(beta[i] for i in S)
        if zmax==0:break
        M=cp2(zmax)
        if previous is not None:assert M<=previous/2
        previous=M
        I={i for i in S if beta[i]>=theta*M}
        d=[((beta[i]/M)//grid)*grid if i in I else F(0) for i in range(n)]
        assert {i for i,v in enumerate(d) if v}==I
        H={i for i in S if W[i]&I}
        assert I<=H
        Hs=sorted(H);Ss=sorted(S)
        f0=solve(sub(A0,Hs),[d[i] for i in Hs])
        f=[F(0)]*n
        for i,v in zip(Hs,f0):f[i]=q*v
        us=solve(sub(L,Ss),[beta[i] for i in Ss])
        u=dict(zip(Ss,us))
        assert max(abs(f[i]-u[i]/M) for i in Ss)<=e/8
        for i in H:
            appearances[i]+=1
            v=min(W[i]&I)
            assert x[i]>=G[i][v]/G[v][v]*x[v]>=G[i][v]/G[v][v]*theta*M
            if first[i] is None:first[i]=(M,G[i][v]/G[v][v]*theta)
            C['cover_appearance_lower_bounds']+=1
        est={i:rd(M*max(F(0),f[i]-e/4),p) for i in Ss}
        assert all(0<=est[i]<=u[i] and u[i]-est[i]<=e*M for i in Ss)
        Fnew={i for i in S if est[i]>=M/8}
        assert Fnew
        for i in Fnew:Y[i]=est[i]
        S-=Fnew
        for i in S:
            for j in sorted(Fnew):
                beta[i]=rd(beta[i]+rd(-L[i][j]*Y[j],p),p)
            assert beta[i]<=L[i][i]*u[i]<M/4
        C['actual_threshold_phases']+=1
    assert stage<=n+1
    assert all((1-eps)*v<=y<=v for y,v in zip(Y,x))
    for i,ct in appearances.items():
        M,c0=first[i]
        # The number of appearances is no greater than the count of possible halving phases after first appearance.
        assert ct<=max(1,-flog(c0)+4)
    C['cover_exact_relative_coordinates']+=n
    C['cover_tiny_entries_rounded_out']+=sum(1 for i in range(n) for j in range(n) if i!=j and L[i][j] and not A0[i][j])
    C['cover_actual_vertices']+=sum(appearances.values())
    # Independent explicit unknown-K cap certificate with enlarged guess.
    KK=16*K
    qq=int(cp2(2**16*n**3*KK*KK/e))
    B0=[[F(ceil(qq*L[i][j])+(n if i==j else 0),qq) for j in range(n)] for i in range(n)]
    z=solve(B0,[F(1)]*n)
    z=[rd(v,flog(cp2(2**20*n*KK))+4) for v in z]
    assert 0<=min(z)<=max(z)<=KK/4
    assert max(abs(v-1) for v in mv(B0,z))<=F(1,8)
    assert min(mv(L,z))>=F(1,2)
    assert max(map(sum,G))<=2*max(z)<=KK/2
    C['condition_certificates']+=1

# Normalized near-identity but arbitrary, extremely weak, and disconnected-after-quantization edges.
for rep in range(36):
    n=rng.randrange(3,9)
    W=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            typ=rng.randrange(4)
            if typ:
                a=p2(-rng.randrange(5,9) if typ==1 else -rng.randrange(250,1100))
                W[i][j]=W[j][i]=a
    L=[[F(i==j)-W[i][j] for j in range(n)] for i in range(n)]
    b=[F(0) if rng.randrange(3)==0 else rng.randrange(1,4)*p2(rng.randrange(-2400,1800)) for _ in range(n)]
    cover_solver(L,b)
# Poorly conditioned actual SPD, possibly zero row slack at many vertices.
for rep in range(15):
    n=rng.randrange(3,7);W=[[F(0)]*n for _ in range(n)]
    for i in range(n-1):W[i][i+1]=W[i+1][i]=p2(-rng.randrange(3,45))
    leak=[F(0)]*n;leak[rng.randrange(n)]=p2(-rng.randrange(40,140))
    D=[sum(row)+leak[i] for i,row in enumerate(W)]
    scale=cp2(max(D))
    L=[[(D[i]*F(i==j)-W[i][j])/scale for j in range(n)] for i in range(n)]
    b=[F(0)]*n;b[rng.randrange(n)]=p2(rng.randrange(-500,500))
    cover_solver(L,b)
print(json.dumps(dict(C),sort_keys=True,indent=2))
