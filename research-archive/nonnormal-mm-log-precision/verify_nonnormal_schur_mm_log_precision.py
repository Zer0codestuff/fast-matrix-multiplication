#!/usr/bin/env python3
"""Exact rational grid controls. No floats, timing, eigenvalue oracle, or probability claim."""
from fractions import Fraction as F
from dataclasses import dataclass
import random, json
rng=random.Random(20261225)
@dataclass(frozen=True)
class Z:
    r:F=F(0); i:F=F(0)
    def __post_init__(self):
        object.__setattr__(self,'r',F(self.r));object.__setattr__(self,'i',F(self.i))
    def __add__(a,b):
        b=z(b);return Z(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a): return Z(-a.r,-a.i)
    def __sub__(a,b): return a+-z(b)
    def __rsub__(a,b): return z(b)+-a
    def __mul__(a,b):
        b=z(b);return Z(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def conj(a): return Z(a.r,-a.i)
    def sq(a): return a.r*a.r+a.i*a.i
    def __truediv__(a,b):
        b=z(b);q=a*b.conj();s=b.sq();return Z(q.r/s,q.i/s)
    def __bool__(a):return bool(a.r or a.i)
def z(a):return a if isinstance(a,Z) else Z(a)
def shape(A):return len(A),len(A[0]) if A else 0
def zeros(m,n):return [[Z() for j in range(n)] for i in range(m)]
def eye(n):return [[z(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[v[i] if i==j else z(0) for j in range(len(v))] for i in range(len(v))]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
def scale(A,x):return [[a*x for a in row] for row in A]
def adj(A):return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]
def mm(A,B):
    return [[sum((a*b for a,b in zip(row,col)),z(0)) for col in zip(*B)] for row in A]
def block(A,B,C,D):return [x+y for x,y in zip(A,B)]+[x+y for x,y in zip(C,D)]
def subblock(A,i,j,k,l):return [row[k:l] for row in A[i:j]]
def fro2(A):return sum(sum(a.sq() for a in row) for row in A)
def maxentry(A):return max(max(abs(a.r),abs(a.i)) for row in A for a in row)
def inv(A):
    n=len(A);X=[row[:]+I for row,I in zip(A,eye(n))]
    for i in range(n):
        t=next(j for j in range(i,n) if X[j][i]);X[i],X[t]=X[t],X[i]
        h=X[i][i];X[i]=[v/h for v in X[i]]
        for j in range(n):
            if j==i:continue
            h=X[j][i]
            if h:X[j]=[a-h*b for a,b in zip(X[j],X[i])]
    return [row[n:] for row in X]
def det(A):
    n=len(A);X=[r[:] for r in A];d=z(1)
    for i in range(n):
        t=next((j for j in range(i,n) if X[j][i]),None)
        if t is None:return z(0)
        if t!=i:X[i],X[t]=X[t],X[i];d=-d
        h=X[i][i];d=d*h
        for j in range(i+1,n):
            q=X[j][i]/h
            X[j]=[a-q*b for a,b in zip(X[j],X[i])]
    return d
def psd(A):
    n=len(A)
    for k in range(1,1<<n):
        I=[i for i in range(n) if k>>i&1]
        q=det([[A[i][j] for j in I] for i in I])
        assert not q.i and q.r>=0
def grid(A,b):
    h=1<<b
    return [[Z(F(round(x.r*h),h),F(round(x.i*h),h)) for x in row] for row in A]
def sym(A):return scale(add(A,adj(A)),F(1,2))
def pow2_bound_sq(t):
    L=2
    while F(L*L)<t:L*=2
    return L
stats=dict(inverse_calls=0,sign_calls=0,mm_calls=0,inverse_cases=0,geometric_exact=0,projectors=0,psd_minors=0,polar_cases=0,schur_cases=0,schur_splits=0,triangular_cases=0,reset_identities=0,certificates=0)
maxres=dict(inv=F(0),sign=F(0),polar=F(0),schur=F(0),orth=F(0),tri=F(0),eig=F(0))
def update(k,v):maxres[k]=max(maxres[k],v)
def prod(A,B,b):
    stats["mm_calls"]+=1;return grid(mm(A,B),b)
def finite_inverse(Y,b,L,e_bits):
    """Only Y, grid, given conservative L and target; no exact inverse here."""
    stats["inverse_calls"]+=1
    n=len(Y);K=2*L*L;I=eye(n)
    H=grid(scale(prod(adj(Y),Y,b),F(1,K)),b)
    P=grid(sub(I,H),b);S=I
    # exact integer bit-length implements the iteration cap.
    J=(K*L*L*(e_bits+L.bit_length()+3)-1).bit_length()
    for _ in range(J):
        S=grid(add(S,prod(P,S,b)),b)
        P=prod(P,P,b)
    return grid(scale(prod(S,adj(Y),b),F(1,K)),b)
def fixed_sign(M,b,N,L,e_bits):
    stats["sign_calls"]+=1
    Y=grid(M,b)
    for _ in range(N):
        Y=grid(scale(add(Y,finite_inverse(Y,b,L,e_bits)),F(1,2)),b)
    return Y
def randmat(m,n,den=8,complex_=False):
    return [[Z(F(rng.randint(-5,5),den),F(rng.randint(-3,3),den) if complex_ else 0) for j in range(n)] for i in range(m)]
def orth_project(P):
    G=add(mm(adj(P),P),mm(adj(sub(eye(len(P)),P)),sub(eye(len(P)),P)))
    E=mm(mm(P,inv(G)),adj(P))
    return G,E
def orth_project_grid(P,b,L):
    I=eye(len(P));R=sub(I,P)
    G=sym(add(prod(adj(P),P,b),prod(adj(R),R,b)))
    G=grid(G,b);Ginv=finite_inverse(G,b,L,b//3)
    return grid(sym(prod(prod(P,Ginv,b),adj(P),b)),b)
def polar_grid(Y,b,N,L):
    m,r=shape(Y);H=grid(sym(prod(adj(Y),Y,b)),b)
    M=block(zeros(r,r),H,eye(r),zeros(r,r))
    S=fixed_sign(M,b,N,L,b//3)
    return prod(Y,subblock(S,r,2*r,0,r),b)
def proj_split(C,cut,b,N,L):
    m=len(C);M=sub(C,scale(eye(m),cut))
    S=fixed_sign(M,b,N,L,b//3);P=grid(scale(sub(eye(m),S),F(1,2)),b)
    r=round(sum(P[i][i].r for i in range(m)))
    if not 0<r<m: return r,eye(m)
    E=orth_project_grid(P,b,L)
    Y1=prod(E,randmat(m,r,2,True),b)
    Y2=prod(sub(eye(m),E),randmat(m,m-r,2,True),b)
    U1=polar_grid(Y1,b,N,L);U2=polar_grid(Y2,b,N,L)
    return r,[x+y for x,y in zip(U1,U2)]
def grid_tri(T,b,L,inject=0):
    n=len(T)
    if n==1:return eye(1),eye(1)
    r=n//2;A=subblock(T,0,r,0,r);B=subblock(T,0,r,r,n);C=subblock(T,r,n,r,n)
    U,_=grid_tri(A,b,L,inject);V,_=grid_tri(C,b,L,inject)
    la=[A[i][i] for i in range(r)];lc=[C[j][j] for j in range(n-r)]
    # exact reference assembly, including any deliberate injected child errors
    F0=mm(mm(inv(U),B),V)
    Y0=[[F0[i][j]/(lc[j]-la[i]) for j in range(n-r)] for i in range(r)]
    W0=block(U,mm(U,Y0),zeros(n-r,r),V)
    D=diag(la+lc)
    ideal=block(mm(mm(U,diag(la)),inv(U)),B,zeros(n-r,r),mm(mm(V,diag(lc)),inv(V)))
    assert mm(W0,D)==mm(ideal,W0)
    err=fro2(sub(ideal,T))
    assert err==fro2(sub(mm(mm(U,diag(la)),inv(U)),A))+fro2(sub(mm(mm(V,diag(lc)),inv(V)),C))
    stats["reset_identities"]+=1
    Fg=prod(prod(finite_inverse(U,b,L,b//3),B,b),V,b)
    Yg=grid([[Fg[i][j]/(lc[j]-la[i]) for j in range(n-r)] for i in range(r)],b)
    Zg=prod(U,Yg,b)
    if inject:
        Zg[0][0]=Zg[0][0]+z(F(inject,1<<(b//2)))
    W=block(U,Zg,zeros(n-r,r),V)
    actual=mm(mm(W,D),inv(W))
    update("tri",fro2(sub(actual,T)))
    assert fro2(sub(actual,T))<F(1,1<<(b//2-12))
    return W,actual

# Matrix inverse exact identity and finite-grid approximations, real and complex.
for n in [2,3,4]:
 for k in range(3):
    Y=add(scale(eye(n),3),randmat(n,n,16,k%2))
    L=pow2_bound_sq(max(fro2(Y),fro2(inv(Y))))
    K=2*L*L;R=sub(eye(n),scale(mm(adj(Y),Y),F(1,K)));P=R;S=eye(n)
    for j in range(4):
        assert scale(mm(S,adj(Y)),F(1,K))==mm(sub(eye(n),P),inv(Y))
        stats["geometric_exact"]+=1
        S=add(S,mm(P,S));P=mm(P,P)
    for b in [56,72]:
        X=finite_inverse(Y,b,L,18)
        rr=fro2(sub(X,inv(Y)));update("inv",rr);assert rr<F(1,1<<34)
        stats["inverse_cases"]+=1

# Oblique projector and polar frame: exact Hermitian congruence and finite grid.
for n in [2,3,4,5]:
 for r in range(1,n):
    F0=randmat(r,n-r,8,True);P=block(eye(r),F0,zeros(n-r,r),zeros(n-r,n-r))
    # rational non-coordinate similarity, unitary rational rotation
    Q=eye(n);Q[0][0]=z(F(3,5));Q[-1][-1]=z(F(3,5));Q[0][-1]=z(F(4,5));Q[-1][0]=z(F(-4,5))
    P=mm(mm(Q,P),adj(Q));assert mm(P,P)==P
    G,E=orth_project(P)
    psd(sub(scale(G,2),eye(n)));stats["psd_minors"]+=(1<<n)-1
    assert E==adj(E) and mm(E,E)==E and mm(E,P)==P and mm(P,E)==E
    stats["projectors"]+=1
    Eg=orth_project_grid(grid(P,72),72,32)
    assert fro2(sub(E,Eg))<F(1,1<<34)
    X=subblock(Q,0,n,0,r);S=diag([z(F(j+2,2)) for j in range(r)])
    Y=mm(X,S);H=mm(adj(Y),Y)
    W=block(zeros(r,r),H,eye(r),zeros(r,r));J=block(zeros(r,r),S,inv(S),zeros(r,r))
    assert mm(J,J)==eye(2*r) and mm(J,W)==mm(W,J)
    Sg=fixed_sign(W,72,10,32,22)
    update("sign",fro2(sub(Sg,J)));assert fro2(sub(Sg,J))<F(1,1<<32)
    Zg=polar_grid(grid(Y,72),72,10,32)
    update("polar",fro2(sub(Zg,X)));assert fro2(sub(Zg,X))<F(1,1<<32)
    stats["polar_cases"]+=1

# General nonnormal partition with explicitly known, separated eigenvalues, no QR oracle.
# Control cuts are fixed dyadic intervals covering all real parts; sketches deterministic seeded.
for n in [2,3,4]:
 T=diag([Z(F(2*j-n+1,8),F(j,32)) for j in range(n)])
 for i in range(n):
  for j in range(i+1,n): T[i][j]=Z(F(rng.randint(-2,2),16),F(1,32))
 Q=eye(n);Q[0][0]=z(F(3,5));Q[-1][-1]=z(F(3,5));Q[0][-1]=z(F(4,5));Q[-1][0]=z(F(-4,5))
 A=grid(mm(mm(Q,T),adj(Q)),88);S=A;U=eye(n);blocks=[(0,n,-1,1)]
 # use fixed cuts midway through consecutive known real-part labels.
 for level in range(n+1):
    if all(j-i==1 for i,j,_,_ in blocks):break
    W=eye(n);new=[]
    for i,j,l,h in blocks:
        if j-i==1:new.append((i,j,l,h));continue
        cut=F((2*((i+j)//2)-n),8)
        r,Zg=proj_split(subblock(S,i,j,i,j),cut,88,14,128)
        assert 0<r<j-i
        for s in range(j-i):
            W[i+s][i:j]=Zg[s]
        new.extend([(i,i+r,l,cut),(i+r,j,cut,h)]);stats["schur_splits"]+=1
    S=prod(prod(adj(W),S,88),W,88);U=prod(U,W,88)
    for ii,(i,j,_,_) in enumerate(new):
        for r in range(i,j):
            for c in range(i):S[r][c]=z(0)
    blocks=new
 assert all(j-i==1 for i,j,_,_ in blocks)
 assert all(not S[i][j] for i in range(n) for j in range(i))
 e=fro2(sub(A,mm(mm(U,S),adj(U))));o=fro2(sub(mm(adj(U),U),eye(n)))
 update("schur",e);update("orth",o)
 assert e<F(1,1<<28) and o<F(1,1<<28)
 stats["schur_cases"]+=1
 V,Tv=grid_tri(S,88,128)
 Vout=prod(U,V,88);D=diag([S[i][i] for i in range(n)])
 Wbar=finite_inverse(Vout,88,128,28)
 R=sub(mm(Wbar,Vout),eye(n))
 err=fro2(sub(A,mm(mm(Vout,D),Wbar)))
 # Exact squared Las Vegas certificate thresholds, epsilon=2^-10
 assert fro2(R)<=F(1,16) and err<=F(1,1<<24)
 assert F(16,9)*fro2(mm(Vout,D))*fro2(R)*fro2(Wbar)<=F(1,1<<24)
 stats["certificates"]+=1
 er=fro2(sub(A,mm(mm(Vout,D),inv(Vout))));update("eig",er);assert er<F(1,1<<20)

# Additional triangular reference controls with injected local errors and close complex gaps.
for n in [2,3,4,5,6,8]:
 for b in [64,80]:
    T=diag([Z(F(j,128),F(j%2,128)) for j in range(n)])
    for i in range(n):
     for j in range(i+1,n):T[i][j]=Z(F(rng.randint(-2,2),512),F(1,1024))
    for inject in [0,1]:
        V,C=grid_tri(T,b,64,inject)
        assert all(V[i][i]==z(1) for i in range(n))
        assert mm(C,V)==mm(V,diag([T[i][i] for i in range(n)]))
        stats["triangular_cases"]+=1
def sci_bound(q): # rational upward dyadic order, no float
    if not q:return "-inf"
    k=q.numerator.bit_length()-q.denominator.bit_length()+1
    return f"2^{k}"
result={"status":"PASS","counts":stats,"max_squared_residual_strict_upper":{k:sci_bound(v) for k,v in maxres.items()},
        "scope":"exact Fraction complex grid kernel and reference/control identities; no stochastic theorem, no timing, no general spectral conditioning certified by fixtures"}
print(json.dumps(result,sort_keys=True,indent=2))
