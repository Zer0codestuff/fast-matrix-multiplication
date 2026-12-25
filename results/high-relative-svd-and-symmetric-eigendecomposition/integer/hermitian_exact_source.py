#!/usr/bin/env python3
"""Exact integer fixed-grid replay; no floating or eigenvalue library."""
from fractions import Fraction as F
from math import comb,isqrt
from collections import Counter
import json,random

BITS=640
S=1<<BITS
C=Counter()

def rn(a,b):
    assert b>0
    q,r=divmod(a,b)
    return q+(2*r>b or (2*r==b and q&1))
def fixed(x):
    x=F(x)
    return rn(x.numerator*S,x.denominator)
def ceil_log2(x):
    x=F(x)
    if x<=1:return 0
    k=max(0,x.numerator.bit_length()-x.denominator.bit_length())
    return k+(F(1<<k)<x)
def nearint(x):return rn(x.numerator,x.denominator)

class Mat:
    def __init__(self,m,n,r=None,i=None):
        self.m,self.n=m,n
        self.r=r if r is not None else [[0]*n for _ in range(m)]
        self.i=i
        if self.i is not None and not any(any(row) for row in self.i):self.i=None
    def gi(self,a,b):return 0 if self.i is None else self.i[a][b]
    @staticmethod
    def eye(n,c=S):return Mat(n,n,[[c if a==b else 0 for b in range(n)] for a in range(n)])
    def subblock(self,a,b,c,d):
        return Mat(b-a,d-c,[row[c:d] for row in self.r[a:b]],None if self.i is None else [row[c:d] for row in self.i[a:b]])
    def adj(self):
        return Mat(self.n,self.m,[[self.r[a][b] for a in range(self.m)] for b in range(self.n)],None if self.i is None else [[-self.i[a][b] for a in range(self.m)] for b in range(self.n)])
    def ax(self,other,sgn=1):
        assert (self.m,self.n)==(other.m,other.n)
        rr=[[self.r[a][b]+sgn*other.r[a][b] for b in range(self.n)] for a in range(self.m)]
        ii=None if self.i is None and other.i is None else [[self.gi(a,b)+sgn*other.gi(a,b) for b in range(self.n)] for a in range(self.m)]
        return Mat(self.m,self.n,rr,ii)
    def scale(self,k):
        k=F(k);p,q=k.numerator,k.denominator
        return Mat(self.m,self.n,[[rn(x*p,q) for x in row] for row in self.r],None if self.i is None else [[rn(x*p,q) for x in row] for row in self.i])
    def mm(self,other):
        assert self.n==other.m
        C['matrix_products']+=1
        m,k,n=self.m,self.n,other.n
        ar,bt=self.r,list(zip(*other.r)) if k else [()]*n
        if self.i is None and other.i is None:
            return Mat(m,n,[[rn(sum(x*y for x,y in zip(row,col)),S) for col in bt] for row in ar])
        ai=self.i if self.i is not None else [[0]*k for _ in range(m)]
        bi=other.i if other.i is not None else [[0]*n for _ in range(k)]
        bit=list(zip(*bi)) if k else [()]*n
        rr=[[rn(sum(ar[a][z]*bt[b][z]-ai[a][z]*bit[b][z] for z in range(k)),S) for b in range(n)] for a in range(m)]
        ii=[[rn(sum(ar[a][z]*bit[b][z]+ai[a][z]*bt[b][z] for z in range(k)),S) for b in range(n)] for a in range(m)]
        return Mat(m,n,rr,ii)
    def sym(self):
        assert self.m==self.n;n=self.n
        r=[[0]*n for _ in range(n)]
        i=[[0]*n for _ in range(n)] if self.i is not None else None
        for a in range(n):
            for b in range(a,n):
                r[a][b]=r[b][a]=rn(self.r[a][b]+self.r[b][a],2)
                if i is not None:
                    i[a][b]=rn(self.i[a][b]-self.i[b][a],2)
                    i[b][a]=-i[a][b]
        return Mat(n,n,r,i)
    def tr(self):return F(sum(self.r[a][a] for a in range(self.n)),S)

def bd(A,B):
    r=[row+[0]*B.n for row in A.r]+[[0]*A.n+row for row in B.r]
    i=None if A.i is None and B.i is None else [[A.gi(a,b) for b in range(A.n)]+[0]*B.n for a in range(A.m)]+[[0]*A.n+[B.gi(a,b) for b in range(B.n)] for a in range(B.m)]
    return Mat(A.m+B.m,A.n+B.n,r,i)
def hs(*arr):
    m=arr[0].m;assert all(a.m==m for a in arr)
    n=sum(a.n for a in arr)
    return Mat(m,n,[sum((a.r[i] for a in arr),[]) for i in range(m)],None if all(a.i is None for a in arr) else [sum(([a.gi(i,j) for j in range(a.n)] for a in arr),[]) for i in range(m)])
def from_truth(re,im=None):
    n=len(re[0]) if re else 0
    return Mat(len(re),n,[[fixed(x) for x in row] for row in re],None if im is None else [[fixed(x) for x in row] for row in im])

def sign(H,t,g,b=90):
    assert 0<g<=1
    n=H.n
    Z=H.ax(Mat.eye(n,fixed(t)),-1).scale(F(1,8))
    q=4*ceil_log2(16/g)+ceil_log2(4*(b+2))
    for _ in range(q):
        Z=Z.scale(3).ax(Z.mm(Z).mm(Z),-1).scale(F(1,2)).sym()
    C['sign_calls']+=1;C['sign_steps']+=q
    return Z
def count(H,t,g):
    C['smoothed_counts']+=1
    return (H.n-sign(H,t,g,20).tr())/2
def N(truth,a,b):return sum(a<=v<=b for v in truth)
def Ucount(H,a,b,rho,truth=None):
    u=nearint(count(H,b+rho/2,rho/2)-count(H,a-rho/2,rho/2))
    assert 0<=u<=H.n
    C['buffered_counts']+=1
    if truth is not None:
        assert N(truth,a,b)<=u<=N(truth,a-rho,b+rho)
        C['buffered_truth_bounds']+=1
    return u
def empty(H,a,b,truth=None):
    M=H.n;L0=b-a
    while M:
        L=b-a
        j1=(a+L/8,a+3*L/8);j2=(a+5*L/8,a+7*L/8)
        m1=Ucount(H,*j1,L/16,truth);m2=Ucount(H,*j2,L/16,truth)
        assert m1+m2<=M
        if m1<=m2:(a,b),M=j1,m1
        else:(a,b),M=j2,m2
        C['empty_quarter_steps']+=1
    t,g=(a+b)/2,(b-a)/2
    assert g>=L0/F(32*(H.n+1)**2)
    if truth is not None:
        assert min((abs(x-t) for x in truth),default=100)>=g
        C['verified_empty_gaps']+=1
    return t,g
def median(H,s,truth=None):
    lo,hi=F(-2),F(2);j=(H.n+1)//2;g=s/256
    while hi-lo>s/16:
        t=(lo+hi)/2
        if count(H,t,g)<j-F(1,2):lo=max(lo,t-g)
        else:hi=min(hi,t+g)
        if truth is not None:
            assert lo<=sorted(truth)[j-1]<=hi
            C['median_truth_bounds']+=1
        C['median_steps']+=1
    return (lo+hi)/2

# Bounded Gram normalization using the literal binomial polynomial.
J=320
coef=[fixed(F(comb(2*j,j),4**j)) for j in range(J+1)]
sqrt_half_int=isqrt(S*S//2)
sqrt_two_int=isqrt(2*S*S)

def polar(W):
    if not W.n:return W
    k=W.n; G=W.adj().mm(W).sym()
    E=Mat.eye(k).ax(G.scale(F(1,2)),-1)
    Z=Mat.eye(k,coef[J])
    for j in range(J-1,-1,-1):
        Z=Z.mm(E).ax(Mat.eye(k,coef[j]))
    C['polar_calls']+=1
    return W.mm(Z.scale(F(sqrt_half_int,S)))
def deflate(H):
    n=H.n;r=nearint(H.tr())
    assert 0<=r<=n
    C['deflation_nodes']+=1
    if r==0:return Mat(n,0)
    if r==n:return Mat.eye(n)
    k=n//2
    A=H.subblock(0,k,0,k);B=H.subblock(k,n,k,n)
    t,g=empty(bd(A,Mat.eye(n-k).ax(B,-1)),F(3,8),F(5,8))
    E=Mat.eye(k).ax(sign(A,t,g)).scale(F(1,2)).sym()
    G=Mat.eye(n-k).ax(sign(B,1-t,g)).scale(F(1,2)).sym()
    X,Y=deflate(E),deflate(G)
    assert X.n+Y.n==r
    W=H.mm(bd(X,Y))
    C['complementary_rank_checks']+=1
    return polar(W)

def spectral(H,s,truth=None):
    n=H.n;C['spectral_nodes']+=1
    if n==0:return Mat(0,0),[],[]
    if n==1:return Mat.eye(1),[H.tr()],[1]
    mu=median(H,s,truth)
    u,gu=empty(H,mu-s/2,mu-s/4,truth)
    v,gv=empty(H,mu+s/4,mu+s/2,truth)
    I=Mat.eye(n)
    PL=I.ax(sign(H,u,gu),-1).scale(F(1,2)).sym()
    PR=I.ax(sign(H,v,gv)).scale(F(1,2)).sym()
    PC=I.ax(PL,-1).ax(PR,-1).sym()
    QL,QC,QR=deflate(PL),deflate(PC),deflate(PR)
    assert QL.n+QC.n+QR.n==n and QC.n>0 and max(QL.n,QR.n)<=n//2
    if truth is not None:
        assert QL.n==sum(x<u for x in truth)
        assert QR.n==sum(x>v for x in truth)
        C['spectral_truth_counts']+=1
    C['balanced_spectral_checks']+=1
    if QL.n:
        VL,dl,gl=spectral(QL.adj().mm(H).mm(QL).sym(),s)
        QL=QL.mm(VL)
    else:dl,gl=[],[]
    if QR.n:
        VR,dr,gr=spectral(QR.adj().mm(H).mm(QR).sym(),s)
        QR=QR.mm(VR)
    else:dr,gr=[],[]
    return hs(QL,QC,QR),dl+[mu]*QC.n+dr,gl+[QC.n]+gr

# Exact reference arithmetic on rational real orthogonal matrices.
def mul(A,B):
    if not A:return []
    bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in A]
def tr(A):return list(map(list,zip(*A)))
def eye(n):return [[F(a==b) for b in range(n)] for a in range(n)]
def ortho(n,rng,steps=3):
    Q=eye(n)
    for _ in range(steps):
        v=[rng.randrange(-5,6) for _ in range(n)]
        d=sum(x*x for x in v)
        if not d:continue
        R=[[F(a==b)-F(2*v[a]*v[b],d) for b in range(n)] for a in range(n)]
        Q=mul(Q,R)
    assert mul(Q,tr(Q))==eye(n)
    return Q
PH=[(1,0),(0,1),(-1,0),(0,-1)]
def phase_multiply(x,y,k):
    a,b=PH[k%4]
    return a*x-b*y,b*x+a*y
def truthdiag(Q,diag,ph=None):
    n=len(Q);ph=ph or [0]*n
    r=[[F(0)]*n for _ in range(n)];im=[[F(0)]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            x=sum(Q[a][j]*Q[b][j]*diag[j][0] for j in range(n))
            y=sum(Q[a][j]*Q[b][j]*diag[j][1] for j in range(n))
            r[a][b],im[a][b]=phase_multiply(x,y,ph[a]-ph[b])
    return r,im

def orth2(Q):
    err=F(0)
    for a in range(Q.n):
        for b in range(Q.n):
            x=sum(Q.r[j][a]*Q.r[j][b]+Q.gi(j,a)*Q.gi(j,b) for j in range(Q.m))
            y=sum(Q.r[j][a]*Q.gi(j,b)-Q.gi(j,a)*Q.r[j][b] for j in range(Q.m))
            x-=S*S*(a==b)
            err+=F(x*x+y*y,S**4)
    return err

def recon2(U,V,diag,target_r,target_i):
    assert U.n==V.n==len(diag)
    err=F(0)
    for a in range(U.m):
        for b in range(V.m):
            x=F(0);y=F(0)
            for k,(dr,di) in enumerate(diag):
                w=U.r[a][k]*V.r[b][k]+U.gi(a,k)*V.gi(b,k)
                z=U.gi(a,k)*V.r[b][k]-U.r[a][k]*V.gi(b,k)
                x+=dr*w-di*z;y+=dr*z+di*w
            x=x/S**2-target_r[a][b]; y=y/S**2-target_i[a][b]
            err+=x*x+y*y
    return err
def ze(m,n):return [[F(0)]*n for _ in range(m)]
def checkbasis(B,r,P):
    assert B.n==r
    assert orth2(B)<=F(1,10**18)
    assert recon2(B,B,[(F(1),F(0))]*r,*P)<=F(1,10**18)
    C['exact_projector_frame_checks']+=1

rng=random.Random(202612251409)
# Exact dyadic scalar spectra; known counts are used only in assertions.
for n in (1,2,4,8,12,16):
    for pattern in range(4):
        if pattern==0:ev=[F(0)]*n
        elif pattern==1:ev=[F(2*(j%3)-2,4) for j in range(n)]
        elif pattern==2:ev=[F(2*j-n,2*n) for j in range(n)]
        else:ev=[F(1,4)+F(j,1<<32) for j in range(n)]
        H=from_truth([[ev[a] if a==b else F(0) for b in range(n)] for a in range(n)])
        # For non-power-of-two denominators, avoid exact count-edge comparisons.
        known=ev if all(S%x.denominator==0 for x in ev) else None
        for a,b in [(F(-3,4),F(-1,4)),(F(-1,4),F(1,4)),(F(1,4),F(3,4))]:
            Ucount(H,a,b,F(1,64),known)
        empty(H,F(-1,2),F(1,2),known)
        median(H,F(1,1024),known)
        C['count_families']+=1

# Actual dense rational projector frames including complex phases, all ranks.
for n in (2,3,4,5,7,9,12):
    Q=ortho(n,rng)
    for r in sorted(set((0,1,n//2,n-1,n))):
        for complex_case in (False,True) if n in (3,5,9) else (False,):
            ph=[rng.randrange(4) for _ in range(n)] if complex_case else None
            P=truthdiag(Q,[(F(j<r),F(0)) for j in range(n)],ph)
            H=from_truth(*P)
            B=deflate(H)
            checkbasis(B,r,P)
            C['complex_deflation_runs']+=int(complex_case)

# Deliberate exact complementary-threshold crossings with nontrivial CSD 2x2.
for p,q in ((3,4),(5,12),(8,15),(20,21),(9,40)):
    h=isqrt(p*p+q*q);assert h*h==p*p+q*q
    Q=[[F(p,h),-F(q,h)],[F(q,h),F(p,h)]]
    P=truthdiag(Q,[(F(1),F(0)),(F(0),F(0))])
    B=deflate(from_truth(*P)); checkbasis(B,1,P)
    C['explicit_csd_runs']+=1

# Full eigensolver on repeated, isolated, very close and mixed signs.
s=F(1,2048)
for n in (2,3,4,5,6,8,10,12):
    for typ in range(3):
        Q=ortho(n,rng,3)
        if typ==0:ev=[F(-3,8) if j==0 else F(5,16) for j in range(n)]
        elif typ==1:ev=[F(2*j-n,2*n) for j in range(n)]
        else:ev=[F((j%3)*2-2,4)+F(j,1<<90) for j in range(n)]
        ph=[rng.randrange(4) for _ in range(n)] if (n+typ)%3==0 else None
        A=truthdiag(Q,[(v,F(0)) for v in ev],ph)
        B,d,groups=spectral(from_truth(*A),s)
        assert B.n==n and sum(groups)==n
        assert orth2(B)<=F(1,10**16)
        assert recon2(B,B,[(x,F(0)) for x in d],*A)<=F(1,10**5)
        assert all(abs(a-b)<=s for a,b in zip(sorted(ev),sorted(d)))
        C['full_diagonalizations']+=1;C['actual_complex_diagonalizations']+=int(ph is not None)
        C['exact_eigenvalue_matches']+=n

# Exact dyadic dense spectral control uses 4x4 normalized Hadamard.
H4=[[F(1,2)*((-1)**((a&b).bit_count())) for b in range(4)] for a in range(4)]
ev=[F(-1,2),F(0),F(0),F(1,2)]
A=truthdiag(H4,[(x,F(0)) for x in ev],[0,1,2,3])
B,d,g=spectral(from_truth(*A),s,ev)
assert recon2(B,B,[(x,F(0)) for x in d],*A)<=F(1,10**6)
C['exact_dense_truth_runs']+=1

# Oblique projector: compute actual normalized QQ*, cut, deflate.
for n,r in ((3,1),(4,2),(5,2),(6,3),(8,5)):
    Q=ortho(n,rng)
    T=[[F(a==b) if a<r and b<r else F(rng.randrange(-4,5),2) if a<r<=b else F(0) for b in range(n)] for a in range(n)]
    P=mul(mul(Q,T),tr(Q))
    assert mul(P,P)==P
    H=from_truth(P);G=H.mm(H.adj()).scale(F(1,256)).sym()
    E=Mat.eye(n).ax(sign(G,F(1,512),F(1,1024))).scale(F(1,2)).sym()
    B=deflate(E);checkbasis(B,r,truthdiag(Q,[(F(j<r),F(0)) for j in range(n)]))
    C['oblique_actual_deflations']+=1

# Normal full simultaneous diagonalization (actual stored H/K compression).
for n in (3,4,6,8):
    Q=ortho(n,rng)
    lam=[(F(j%2-1,4),F(2*j-n,2*n)) for j in range(n)]
    ph=[rng.randrange(4) for _ in range(n)]
    A=truthdiag(Q,lam,ph)
    H=truthdiag(Q,[(x,F(0)) for x,y in lam],ph)
    K=truthdiag(Q,[(y,F(0)) for x,y in lam],ph)
    U,dh,groups=spectral(from_truth(*H),s); KM=from_truth(*K)
    out=[]; diag=[];at=0
    for g in groups:
        W=U.subblock(0,n,at,at+g)
        V,dk,_=spectral(W.adj().mm(KM).mm(W).sym(),s)
        out.append(W.mm(V));diag.extend((dh[at],x) for x in dk);at+=g
    U=hs(*out)
    assert orth2(U)<=F(1,10**15)
    assert recon2(U,U,diag,*A)<=F(1,10**5)
    C['actual_normal_diagonalizations']+=1

# Positive spectral part of Hermitian dilation, then true thin SVD.
for m,n,r in ((3,4,2),(4,3,3),(5,5,3),(6,4,2),(4,6,3)):
    L=ortho(m,rng);R=ortho(n,rng)
    sv=[F(j+1,2*r+2) for j in range(r)]
    A=[[sum(L[a][j]*sv[j]*R[b][j] for j in range(r)) for b in range(n)] for a in range(m)]
    H=Mat(m+n,m+n)
    re=[[F(0)]*(m+n) for _ in range(m+n)]
    for a in range(m):
        for b in range(n):re[a][m+b]=re[m+b][a]=A[a][b]
    H=from_truth(re)
    t,g=empty(H,s,2*s)
    P=Mat.eye(m+n).ax(sign(H,t,g)).scale(F(1,2)).sym()
    W=deflate(P)
    assert W.n==r
    X,d,_=spectral(W.adj().mm(H).mm(W).sym(),s)
    W=W.mm(X)
    U=W.subblock(0,m,0,r).scale(F(sqrt_two_int,S))
    V=W.subblock(m,m+n,0,r).scale(F(sqrt_two_int,S))
    assert orth2(U)<=F(1,10**13) and orth2(V)<=F(1,10**13)
    assert recon2(U,V,[(x,F(0)) for x in d],A,ze(m,n))<=F(1,10**5)
    assert all(abs(a-b)<=s for a,b in zip(sorted(sv),sorted(d)))
    C['actual_thin_svds']+=1

# Exact polynomial convergence controls for scalar sign and bounded inverse root.
for p in range(1,32):
    for sg in (-1,1):
        H=Mat.eye(1,fixed(F(sg,1<<p)))
        Z=sign(H,F(0),F(1,1<<p),30)
        assert abs(F(Z.r[0][0],S)-sg)<=F(1,1<<30)
        C['scalar_sign_bounds']+=1
# Exact binomial remainder estimate used in normalization proof (fixture degree).
assert 12*F(11,12)**(J+1) < F(1,10**10)

print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
