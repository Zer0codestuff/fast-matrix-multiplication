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


# End-to-end structural controls with UNKNOWN eigenvalues to the subdivision driver.
# Fixed finite discrete sketches/regularizing perturbations are fixture choices;
# actual high-probability normal sampler/probability estimates are analytic.
# No exact inverse or spectrum is used to choose cuts/frames or decode in the
# end-to-end solver; exact inverses below certify computed residuals only.
extra=dict(defective_inputs=0,nontriangular_regularized=0,adaptive_splits=0,
           adaptive_levels=0,empty_side_cuts=0,accepted_certificates=0,
           robust_mm_cases=0,robust_mm_cells=0,nonzero_similarity_errors=0,
           qr_cases=0,qr_splits=0)
other=dict(regularization=F(0),raw_schur=F(0),raw_eig=F(0),mm_integer=F(0),
           qr=F(0),qrorth=F(0))
def upp(k,q):other[k]=max(other[k],q)
def rectangular_frame(P,r,b,N,L):
    m=len(P);E=grid(sym(P),b)
    while True: # FIXTURE ONLY: fixed cap; no trial probability inference
        break
    U1=polar_grid(prod(E,randmat(m,r,2,True),b),b,N,L)
    U2=polar_grid(prod(sub(eye(m),E),randmat(m,m-r,2,True),b),b,N,L)
    return [x+y for x,y in zip(U1,U2)]
def adaptive_schur(M,b,N,L):
    n=len(M); S=grid(M,b); Q=eye(n)
    # fixed public offsets and alternating axes; no use of true lambda labels
    cells=[(0,n,F(-1),F(1)+F(1,128),F(-1),F(1)+F(3,256))]
    for level in range(28):
        if all(j-i==1 for i,j,_,_,_,_ in cells):break
        W=eye(n);children=[];changed=False
        for i,j,a,c,d,e in cells:
            m=j-i
            if m==1:
                children.append((i,j,a,c,d,e));continue
            cut=(a+c)/2 if level%2==0 else (d+e)/2
            C=subblock(S,i,j,i,j)
            if level%2:C=scale(C,Z(0,-1))
            r,Zg=proj_split(C,cut,b,N,L)
            assert 0<=r<=m
            extra['adaptive_splits']+=int(0<r<m)
            extra['empty_side_cuts']+=int(not 0<r<m)
            if 0<r<m:
                changed=True
                for t in range(m):W[i+t][i:j]=Zg[t]
            if level%2==0:
                if r:children.append((i,i+r,a,cut,d,e))
                if r<m:children.append((i+r,j,cut,c,d,e))
            else:
                if r:children.append((i,i+r,a,c,d,cut))
                if r<m:children.append((i+r,j,a,c,cut,e))
        if changed:
            S=prod(prod(adj(W),S,b),W,b);Q=prod(Q,W,b)
            for i,j,*_ in children:
                for r in range(i,j):
                    for k in range(i):S[r][k]=z(0)
        cells=children;extra['adaptive_levels']+=1
    assert all(j-i==1 for i,j,*_ in cells)
    assert all(not S[i][j] for i in range(n) for j in range(i))
    return Q,S

for n in [2,3,4]:
    J=zeros(n,n)
    for i in range(n-1):J[i][i+1]=z(F(1,8))
    assert fro2(J)>0 and not any(a for row in mm(J,J) for a in row) if n==2 else True
    M=J
    # Non-coordinate defective conjugation: exact dyadic Hadamard if n=4.
    if n==4:
        H=[[z(F((-1)**((i&j).bit_count()),2)) for j in range(4)] for i in range(4)]
        assert mm(H,adj(H))==eye(4)
        M=mm(mm(H,J),adj(H))
    power=eye(n)
    for _ in range(n-1):power=mm(power,M)
    assert fro2(power)>0 and fro2(mm(power,M))==0
    extra['defective_inputs']+=1
    # fixed small dyadic dense perturbation; no true eigs provided to controller.
    G=randmat(n,n,2048,True)
    R=add(M,G)
    extra['nontriangular_regularized']+=int(any(R[i][j] for i in range(n) for j in range(i)))
    upp('regularization',fro2(G));assert fro2(G)<F(1,1<<10)
    b=160;L=1<<16;N=25
    U,T=adaptive_schur(R,b,N,L)
    eps=F(1,16)
    D=diag([T[i][i] for i in range(n)])
    V,Tref=grid_tri(T,b,L)
    Vout=prod(U,V,b)
    Wbar=finite_inverse(Vout,b,L,48)
    ort=fro2(sub(mm(adj(U),U),eye(n)));es=fro2(sub(M,mm(mm(U,T),adj(U))))
    upp('raw_schur',es)
    assert es<=eps*eps/4 and ort<=eps*eps/4
    Zres=sub(mm(Wbar,Vout),eye(n))
    er=fro2(sub(M,mm(mm(Vout,D),Wbar)))
    assert fro2(Zres)<=F(1,16) and er<=eps*eps/16
    assert F(16,9)*fro2(mm(Vout,D))*fro2(Zres)*fro2(Wbar)<=eps*eps/16
    upp('raw_eig',fro2(sub(M,mm(mm(Vout,D),inv(Vout)))))
    extra['accepted_certificates']+=1

# Robust exact-integer reverse reduction. Generate true target basis plus a
# deliberately perturbed similarity (every output column correspondingly
# phased/rescaled), not an eigenvalue oracle. Certify backward residual exactly
# before invoking the standalone O(n^2) decoder.
for n in [2,3,5,8]:
 for b in [3,8,16]:
    AA=[[z(rng.randint(-(1<<b),1<<b)) for _ in range(n)] for _ in range(n)]
    BB=[[z(rng.randint(-(1<<b),1<<b)) for _ in range(n)] for _ in range(n)]
    alpha=1<<(32*n*(1<<b)-1).bit_length()
    h=F(1,16*(1<<n.bit_length()))
    ds=[z(F(3,4)+(j+1)*h) for j in range(n)]
    X,Y=scale(AA,F(1,alpha)),scale(BB,F(1,alpha))
    D0=diag([z(0)]*n+[z(F(1,4))]*n+ds)
    M=zeros(3*n,3*n)
    for i in range(n):
        M[n+i][n+i]=z(F(1,4));M[2*n+i][2*n+i]=ds[i]
        M[i][n:2*n]=X[i];M[n+i][2*n:]=Y[i]
    G=[[Y[i][j]/(ds[j]-F(1,4)) for j in range(n)] for i in range(n)]
    Z0=mm(X,G);C=[[Z0[i][j]/ds[j] for j in range(n)] for i in range(n)]
    V=eye(3*n)
    for i in range(n):
        V[i][n:2*n]=scale(X,4)[i];V[i][2*n:]=C[i];V[n+i][2*n:]=G[i]
    assert mm(M,V)==mm(V,D0)
    eps=h/(128*alpha*alpha)
    # small nonzero perturbed basis and shifted eigenvalues; exact dyadic rounds.
    bits=(eps.denominator.bit_length())+16+2*n.bit_length()
    eta=F(1,1<<bits)
    for i in range(3*n):
        for j in range(3*n):
            V[i][j]=V[i][j]+Z(eta*rng.randint(-3,3),eta*rng.randint(-2,2))
    D1=add(D0,scale(eye(3*n),eta))
    V=grid(V,bits+8)
    E=fro2(sub(M,mm(mm(V,D1),inv(V))))
    assert E<=eps*eps and E>0
    extra['nonzero_similarity_errors']+=1
    cols=list(range(3*n));rng.shuffle(cols)
    vals=[D1[j][j] for j in cols]
    # extreme arbitrary column gauges and phases, not a normalized output.
    U=zeros(3*n,3*n)
    for c,j in enumerate(cols):
        length=24+4*c
        s=Z(F(1,1<<length),F((-1)**c,1<<(length+2))) if c%2 else Z(1<<length,1<<(length-1))
        for i in range(3*n):U[i][c]=V[i][j]*s
    want=mm(AA,BB);done=set()
    for col,mu in enumerate(vals):
        j=round((mu.r-F(3,4))/h)-1
        if not 0<=j<n:continue
        assert j not in done
        done.add(j)
        w=U[2*n+j][col];assert w
        for i in range(n):
            x=mu*(mu-F(1,4))*(U[i][col]/w)*(alpha*alpha)
            assert round(x.r)==want[i][j].r
            err=(x-want[i][j]).sq();assert err<F(1,1024);upp('mm_integer',err)
            extra['robust_mm_cells']+=1
    assert len(done)==n
    extra['robust_mm_cases']+=1

# Balanced projector QR using true actual stored prefixes (no Cholesky).
for n in [2,3,4,5]:
    b=100;L=1<<12;N=20
    Y=add(eye(n),randmat(n,n,16,True));R=Y;Q=eye(n)
    blocks=[(0,n)]
    for k in range(n):
        if all(j-i==1 for i,j in blocks):break
        W=eye(n);new=[]
        for i,j in blocks:
            m=j-i
            if m==1:new.append((i,j));continue
            r=m//2
            X=subblock(R,i,j,i,i+r)
            H=grid(sym(prod(adj(X),X,b)),b)
            P=prod(prod(X,finite_inverse(H,b,L,b//3),b),adj(X),b)
            U=rectangular_frame(P,r,b,N,L)
            for s in range(m):W[i+s][i:j]=U[s]
            new.extend([(i,i+r),(i+r,j)])
            extra['qr_splits']+=1
        R=prod(adj(W),R,b);Q=prod(Q,W,b)
        for i,j in new:
            for u in range(i,j):
                for v in range(i):R[u][v]=z(0)
        blocks=new
    assert all(not R[i][j] for i in range(n) for j in range(i))
    rr=fro2(sub(Y,mm(Q,R)));oo=fro2(sub(mm(adj(Q),Q),eye(n)))
    assert rr<F(1,1<<24) and oo<F(1,1<<24)
    upp('qr',rr);upp('qrorth',oo);extra['qr_cases']+=1

def sci(q):
    if not q:return '-inf'
    return f'2^{q.numerator.bit_length()-q.denominator.bit_length()+1}'
print(json.dumps({'status':'PASS','counts':extra,'kernel_counts':stats,
    'max_squared_residual_strict_upper':{k:sci(v) for k,v in other.items()},
    'scope':'exact rational grid finite fixtures with defective raw inputs, no spectral oracle for cuts; discrete fixture perturbations and sketches, not probability or runtime evidence'},indent=2,sort_keys=True))
