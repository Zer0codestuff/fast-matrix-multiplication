#!/usr/bin/env python3
"""Exact finite controls: capped graph, bottleneck cut, coarse comparison and normalized gauge."""
from fractions import Fraction as F
from collections import Counter,defaultdict
import random,json
rng=random.Random(9265358979);C=Counter()
def p2(e):return F(2)**e
def flog(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e):e-=1
    assert p2(e)<=x<p2(e+1)
    return e
def cp2(x):
    e=flog(x);return p2(e if x==p2(e) else e+1)
def mv(A,x):return [sum((a*b for a,b in zip(row,x)),F(0)) for row in A]
def solve(A,b):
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
    assert mv(A,x)==list(b);return x
def inv(A):
    return [list(z) for z in zip(*(solve(A,[F(i==j) for i in range(len(A))]) for j in range(len(A))))]
def lap(W):
    n=len(W)-1
    return [[sum(W[i+1]) if i==j else -W[i+1][j+1] for j in range(n)] for i in range(n)]
def bottleneck(W):
    N=len(W); c=[F(0)]*N
    c[0]=max(max(row) for row in W)
    for _ in range(N):
        for i in range(1,N):
            c[i]=max([c[i]]+[min(W[i][j],c[j]) for j in range(N)])
    assert all(v>0 for v in c)
    return c[1:]
def spd(A):
    T=[row[:] for row in A];n=len(T)
    for j in range(n):
        d=T[j][j]; assert d>0
        for i in range(j+1,n):
            for k in range(j+1,n):T[i][k]-=T[i][j]*T[j][k]/d

def fixture(W,b,eps=F(1,16)):
    n=len(W)-1;m=sum(W[i][j]>0 for i in range(n+1) for j in range(i))
    c=bottleneck(W); M=cp2(2**10*n*n*(m+n)/eps);zeta=n*(m+n)/M
    A=lap(W);G=inv(A);x=mv(G,b)
    for i in range(n):assert G[i][i]>=1/((m+n)*c[i])
    Wp=[r[:] for r in W]; parent=list(range(n))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    for i in range(n):
        for j in range(i):
            w=W[i+1][j+1];Mij=M*min(c[i],c[j])
            if w>Mij:
                assert c[i]==c[j];parent[root(i)]=root(j)
                Wp[i+1][j+1]=Wp[j+1][i+1]=Mij
                C['actual_capped_edges']+=1
    assert bottleneck(Wp)==c
    A1=lap(Wp);G1=inv(A1);y=mv(G1,b)
    for i in range(n):
        assert G1[i][i]>=1/((m+n)*c[i])
        for j in range(i):
            if Wp[i+1][j+1]<W[i+1][j+1]:
                for Fm in [G,G1]:
                    assert Fm[i][i]+Fm[j][j]-2*Fm[i][j]<=1/Wp[i+1][j+1]
                    assert Fm[i][j]>=min(Fm[i][i],Fm[j][j])*(1-(m+n)/M)
    keys=sorted(set(root(i) for i in range(n)))
    group=[keys.index(root(i))+1 for i in range(n)]
    ng=len(keys);WC=[[F(0)]*(ng+1) for _ in range(ng+1)];bc=[F(0)]*ng
    for i in range(n):
        bc[group[i]-1]+=b[i]
        for j in range(i+1):
            gi=group[i];gj=0 if j==0 else group[j-1]
            if gi!=gj:
                WC[gi][gj]+=W[i+1][j];WC[gj][gi]+=W[i+1][j]
                assert W[i+1][j]==Wp[i+1][j]
    coarse=solve(lap(WC),bc)
    for vec in (x,y):
        X=[max(vec[i] for i in range(n) if group[i]==j+1) for j in range(ng)]
        theta=[vec[i]/X[group[i]-1] if X[group[i]-1] else F(1) for i in range(n)]
        assert all(1-zeta<=a<=1 for a in theta)
        # Exact contracted directed edge weights scaled at actual emitting endpoint.
        D=[[F(0)]*ng for _ in range(ng)]
        for i in range(n):
            gi=group[i]-1
            D[gi][gi]+=W[i+1][0]*theta[i]
            for j in range(n):
                gj=group[j]-1
                if gi!=gj:
                    D[gi][gi]+=W[i+1][j+1]*theta[i]
                    D[gj][gi]-=W[i+1][j+1]*theta[i]
        assert mv(D,X)==bc
        assert all((1-zeta)**ng*u<=v and v*(1-zeta)**ng<=u for u,v in zip(coarse,X))
        C['contracted_exact_balance']+=ng
    assert all((1-eps/16)*u<=v<=(1+eps/16)*u for u,v in zip(x,y))
    C['relative_cap_coordinates']+=n
    h=[p2(-(flog(v)//2)) for v in c]
    B=[[A1[i][j]*h[i]*h[j] for j in range(n)] for i in range(n)]
    Bmin=[[a-F(i==j,8*n*n) for j,a in enumerate(row)] for i,row in enumerate(B)]
    spd(Bmin)
    assert max(sum(abs(a) for a in row) for row in B)<=8*(m+n)*M
    v=solve(B,[F(1)]*n)
    assert all(t>0 for t in v)
    # Approximate v downward to an ordinary grid sufficiently fine for row certificate.
    q=cp2(2**12*n*max(F(1),max(sum(abs(a) for a in row) for row in B)))
    v0=[F(t*q//1)/q for t in v]
    assert min(v0)>0 and min(mv(B,v0))>=F(1,2)
    D=[[B[i][j]*v0[i]*v0[j] for j in range(n)] for i in range(n)]
    assert min(map(sum,D))>0
    z=solve(D,[b[i]*h[i]*v0[i] for i in range(n)])
    assert [z[i]*h[i]*v0[i] for i in range(n)]==y
    C['gauged_exact_coordinates']+=n
    C['bottleneck_normalization_cases']+=1

# High-edge clusters with tiny ground leak and multiple differently scaled branches.
for rep in range(50):
    n=rng.randrange(2,7);W=[[F(0)]*(n+1) for _ in range(n+1)]
    for i in range(1,n):
        W[i][i+1]=W[i+1][i]=p2(rng.randrange(-40,300))
    for i in range(1,n+1):
        if i==1 or rng.randrange(3)==0:W[0][i]=W[i][0]=p2(rng.randrange(-800,-200))
        for j in range(1,i-1):
            if rng.randrange(4)==0:W[i][j]=W[j][i]=p2(rng.randrange(-700,300))
    b=[F(0) if rng.randrange(2)==0 else p2(rng.randrange(-500,500)) for _ in range(n)]
    fixture(W,b)
for rep in range(18):
    n=6;W=[[F(0)]*(n+1) for _ in range(n+1)]
    W[0][1]=W[1][0]=p2(-300)
    W[0][4]=W[4][0]=p2(-1000)
    for i in [1,2,4,5]:W[i][i+1]=W[i+1][i]=p2(rng.randrange(-20,100))
    W[3][4]=W[4][3]=p2(-1200)
    b=[F(0) for _ in range(n)];b[rng.randrange(n)]=F(1)
    fixture(W,b)
# Sparse signed block sums, compare literal exact sum and sign on finite exponents.
for _ in range(300):
    terms=[(rng.randrange(-255,256),rng.randrange(-2000,2000)) for j in range(rng.randrange(1,20))]
    budget=sum(abs(c) for c,e in terms);w=(8*(budget+2)-1).bit_length();R=2**w
    a=defaultdict(int)
    for c,e in terms:q,r=divmod(e,w);a[q]+=c*2**r
    k={q:round(F(v,R)) for q,v in a.items()}
    b=defaultdict(int)
    for q,t in a.items():b[q]+=t-R*k[q];b[q+1]+=k[q]
    s=sum((c*p2(e) for c,e in terms),F(0))
    assert sum((c*p2(q*w) for q,c in b.items()),F(0))==s
    high=max((q for q in b if b[q]),default=None)
    assert (s==0 and high is None) or (high is not None and abs(s)>=p2(high*w)/4 and ((s>0)==(b[high]>0)))
    C['sparse_signed_compact_sums']+=1
print(json.dumps(dict(C),sort_keys=True,indent=2))
