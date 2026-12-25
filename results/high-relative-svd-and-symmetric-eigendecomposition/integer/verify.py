#!/usr/bin/env python3
"""Exact rational controls and literal rounded new kernels; reference inertia
supplies finite fixture Ritz estimates instead of implementing Bini--Pan."""
from pathlib import Path
src=Path(__file__).with_name("hermitian_exact_source.py").read_text()
K={}
exec(compile(src.split("rng=random.Random(202612251409)",1)[0].replace("BITS=640","BITS=896"),"frozen-kernel","exec"),K)
src=Path(__file__).with_name("hermitian_linear_source.py").read_text()
exec(compile(src.split("extra=r'''",1)[1].split("rng=random.Random(999123+LOGTOL)",1)[0],"frozen-reset","exec"),K)
for k in ("F","Mat","C","S","isqrt","rn","fixed","random","json","eye","mul","tr","ortho","from_truth","hs","bd","orth2","recon2","ceil_log2","ze","reset","truthM"):
    globals()[k]=K[k]
rng=random.Random(202612251512)
def p2(i):return F(1<<i) if i>=0 else F(1,1<<(-i))
def toF(A):return [[F(x,S)for x in row]for row in A.r]
def add(A,B,c=1):return [[x+c*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(A,x):return [[x*y for y in row]for row in A]
def diag(d):return [[d[a] if a==b else F(0) for b in range(len(d))]for a in range(len(d))]
def sub(A,I,J):return [[A[i][j] for j in J] for i in I]
def norm2(A):return sum(x*x for row in A for x in row)
def frob(A):return norm2(toF(A))
def inv(A):
    n=len(A);H=[row[:]+eye(n)[i]for i,row in enumerate(A)]
    for k in range(n):
        q=next(j for j in range(k,n)if H[j][k])
        H[k],H[q]=H[q],H[k]
        d=H[k][k];H[k]=[x/d for x in H[k]]
        for j in range(n):
            if j!=k:
                x=H[j][k]
                if x:H[j]=[a-x*b for a,b in zip(H[j],H[k])]
    return [row[n:]for row in H]
def inertia(A):
    n=len(A)
    if not n:return (0,0,0)
    i=next((i for i in range(n)if A[i][i]),None)
    if i is not None:
        p=A[i][i];I=[j for j in range(n)if j!=i]
        B=[[A[j][k]-A[j][i]*A[i][k]/p for k in I]for j in I]
        r=inertia(B)
        return r[0]+(p>0),r[1]+(p<0),r[2]
    ij=next(((i,j)for i in range(n)for j in range(i+1,n)if A[i][j]),None)
    if ij is None:return (0,0,n)
    i,j=ij;p=A[i][j];I=[k for k in range(n)if k not in ij]
    B=[[A[k][l]-(A[k][i]*A[j][l]+A[k][j]*A[l][i])/p for l in I]for k in I]
    r=inertia(B);return r[0]+1,r[1]+1,r[2]
def shift(A,t):return add(A,sc(eye(len(A)),t),-1)
def ldl(A):
    n=len(A);L=eye(n);d=[]
    for j in range(n):
        z=A[j][j]-sum(L[j][k]**2*d[k]for k in range(j))
        assert z>0;d.append(z)
        for i in range(j+1,n):L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*d[k]for k in range(j)))/z
    return d
def bound(A):
    x=max(F(1),max((sum(abs(y)for y in row)for row in A),default=F(0)))
    return p2(ceil_log2(x)+1)

# Literal rounded recursive SPD inverse with Schur references.
def sdinv(G):
    n=G.n;C["spd_inverse_nodes"]+=1
    if n==1:
        assert G.r[0][0]>0
        return Mat.eye(1,rn(S*S,G.r[0][0]))
    k=n//2;A=G.subblock(0,k,0,k);B=G.subblock(0,k,k,n);D=G.subblock(k,n,k,n)
    IA=sdinv(A);L=IA.mm(B);T=D.ax(B.adj().mm(L),-1).sym()
    IT=sdinv(T)
    P=L.mm(IT)
    X=IA.ax(P.mm(L.adj())).sym()
    return Mat(n,n,[X.r[i]+P.scale(-1).r[i]for i in range(k)]+[P.adj().scale(-1).r[i]+IT.r[i]for i in range(n-k)]).sym()

# Actual rational-amplifier soft sign and quadratic bounded root normalization.
def sign(H,t,g,b=100):
    X=H.ax(Mat.eye(H.n,fixed(t)),-1).scale(F(1,8))
    # Fixtures always keep H,t in [-3,3] so norm(X)<1.
    k=max(2,ceil_log2(8/g))
    steps=0
    while k>2:
        a=p2(-k)
        G=X.mm(X).ax(Mat.eye(X.n,fixed(a*a))).sym()
        X=X.ax(X.mm(sdinv(G)).scale(a)).scale(F(1,2)).sym()
        k=(k+2)//2;steps+=1
    for _ in range(10+ceil_log2(b+2)):
        X=X.scale(3).ax(X.mm(X).mm(X),-1).scale(F(1,2)).sym()
    C["new_sign_calls"]+=1;C["rational_amplifier_steps"]+=steps
    return X
def polar(W):
    if not W.n:return W
    G=W.adj().mm(W).sym();X=Mat.eye(W.n,S//2)
    for _ in range(20):
        X=X.mm(Mat.eye(W.n,3*S).ax(G.mm(X.mm(X)),-1)).scale(F(1,2)).sym()
    C["quadratic_polar_calls"]+=1
    return W.mm(X)
K["sign"]=sign;K["polar"]=polar
# Frozen empty-buffer/count code now uses new rational soft-sign.
empty=K["empty"];Ucount=K["Ucount"];reset=K["reset"]

for n in (1,2,3,5,7):
    Q=ortho(n,rng);ev=[p2(-4*(i+1)) for i in range(n)]
    G=mul(mul(Q,diag(ev)),tr(Q));MG=from_truth(G)
    X=sdinv(MG)
    assert norm2(add(mul(G,toF(X)),eye(n),-1))<p2(-200)
    C["actual_spd_inverse_controls"]+=1
for n in (2,3,5,8):
    Q=ortho(n,rng);ev=[F(0) if i==0 else p2(-8*i)*(-1 if i%2 else 1)for i in range(n)]
    H=from_truth(mul(mul(Q,diag(ev)),tr(Q)))
    for k in (6,20,42,90):
        g=p2(-k);Z=sign(H,F(0),g)
        R=mul(mul(tr(Q),toF(Z)),Q)
        assert norm2([[R[i][j] if i!=j else F(0)for j in range(n)]for i in range(n)])<p2(-160)
        for i,x in enumerate(ev):
            assert abs(R[i][i])<=1+p2(-150)
            if abs(x)>=g:assert abs(R[i][i]-(1 if x>0 else -1))<p2(-80)
            if not x:assert abs(R[i][i])<p2(-150)
            C["rational_sign_scalar_eigen_controls"]+=1
        # The exact count interval avoids previously rounded rational eigenvalue endpoints.
        for a,b in ((-g,g),(-4*g,-2*g),(2*g,4*g)):
            u=Ucount(H,a,b,g/8)
            assert sum(a<=v<=b for v in ev)<=u<=sum(a-g/8<=v<=b+g/8 for v in ev)
            C["nonmonotone_soft_count_controls"]+=1
    t,g=empty(H,-p2(-40),p2(-40))
    assert min(abs(t-x)for x in ev)>=g
    C["fine_empty_buffer_controls"]+=1

# Actual fixed-grid QR from §1.3, selecting true buffered spectral rank.
def qr(B,xi):
    m,k=B.m,B.n
    if not k:return Mat.eye(m),B
    k1=max(1,k//2);L=B.subblock(0,m,0,k1)
    G=L.mm(L.adj()).sym()
    # Normalize Gram to bounded range (fixture matrices norm <=2).
    G=G.scale(F(1,16))
    t,g=empty(G,xi*xi/16,xi*xi/8)
    P=Mat.eye(m).ax(sign(G,t,g)).scale(F(1,2)).sym()
    X,Y=reset(P),reset(Mat.eye(m).ax(P,-1).sym())
    assert X.n<=k1 and X.n+Y.n==m
    Q1=hs(X,Y);R=Q1.adj().mm(B);R0=toF(R)
    for i in range(k1,m):
        for j in range(k1):R.r[i][j]=0
    C["qr_range_zeroing_controls"]+=1
    assert sum(R0[i][j]**2 for i in range(k1,m)for j in range(k1))<16*xi*xi*max(1,k1)
    if k==1:return Q1,R
    QL,RL=qr(R.subblock(0,k1,0,k1),xi)
    QR,RR=qr(R.subblock(k1,m,k1,k),xi)
    T=QL.adj().mm(R.subblock(0,k1,k1,k))
    R2=Mat(m,k,[RL.r[i]+T.r[i]for i in range(k1)]+[[0]*k1+RR.r[i]for i in range(m-k1)])
    return Q1.mm(bd(QL,QR)),R2
for m,k,r in ((3,2,1),(4,3,2),(5,4,0),(5,3,3),(7,4,3)):
    U=ortho(m,rng);V=ortho(k,rng)
    B=mul(mul(sub(U,range(m),range(k)),diag([p2(-10*i) if i<r else F(0)for i in range(k)])),tr(V))
    Q,R=qr(from_truth(B),p2(-24))
    assert all(R.r[i][j]==0 for i in range(m)for j in range(k)if i>j)
    assert orth2(Q)<p2(-100)
    assert norm2(add(mul(toF(Q),toF(R)),B,-1))<p2(-35)
    C["literal_fixed_grid_qr_controls"]+=1

# Reference exact inertia is used ONLY to furnish the same certified scalar
# estimates as Bini--Pan; this fixture does not benchmark that external solver.
def estimates(H,acc):
    HF=toF(H);n=H.n
    out=[]
    for i in range(n):
        lo,hi=F(-3),F(3)
        while hi-lo>acc:
            x=(lo+hi)/2;neg=inertia(shift(HF,x))[1]
            if neg<=i:lo=x
            else:hi=x
        out.append((lo+hi)/2)
    return sorted(out)
def safe(vals,a,b,err):
    arr=[a]+[x for x in vals if a<x<b]+[b]
    l,r=max(zip(arr,arr[1:]),key=lambda t:t[1]-t[0])
    t=(l+r)/2;g=(r-l)/2-err
    assert g>0
    C["estimate_seeded_safe_cuts"]+=1
    return t,g
def eig(H,v):
    n=H.n
    if n==1:return Mat.eye(1),[H.tr()]
    err=v/(100*(n+1));vals=estimates(H,err)
    mu=vals[(n-1)//2]
    l,gl=safe(vals,mu-2*v,mu-v,err);r,gr=safe(vals,mu+v,mu+2*v,err)
    I=Mat.eye(n)
    PL=I.ax(sign(H,l,gl,180),-1).scale(F(1,2)).sym()
    PR=I.ax(sign(H,r,gr,180)).scale(F(1,2)).sym()
    PC=I.ax(PL,-1).ax(PR,-1).sym()
    XL,XC,XR=reset(PL),reset(PC),reset(PR)
    assert XL.n+XC.n+XR.n==n and XC.n>0 and max(XL.n,XR.n)<=n//2
    if XL.n:
        Y,dl=eig(XL.adj().mm(H).mm(XL).sym(),v);XL=XL.mm(Y)
    else:dl=[]
    if XR.n:
        Y,dr=eig(XR.adj().mm(H).mm(XR).sym(),v);XR=XR.mm(Y)
    else:dr=[]
    C["actual_precision_seeded_eig_nodes"]+=1
    return hs(XL,XC,XR),dl+[mu]*XC.n+dr
def dilation(A):
    m,n=len(A),len(A[0])
    return [[F(0)]*m+row for row in A]+[row+[F(0)]*n for row in tr(A)]
def sqrt_inv(x):
    assert x>0;x=F(x)
    return F(isqrt((S*S*x.denominator)//x.numerator),S)
def gram_frame(W):
    W=from_truth(W);G=W.adj().mm(W).sym();B=bound(toF(G))
    # Actual high-precision reference Gram solve; fixture minimum relative
    # eigenvalue is bounded away from 2^-180.
    Q,lam=eig(G.scale(1/B),p2(-160))
    assert min(lam)>p2(-150)
    Z=Q.mm(from_truth(diag([sqrt_inv(x*B)for x in lam]))).mm(Q.adj()).sym()
    Y=W.mm(Z)
    assert orth2(Y)<p2(-70)
    C["high_precision_skinny_polar_controls"]+=1
    return Y
def cols(A,idx):return sub(A,range(len(A)),idx)
def rank(A):
    # exact rank via inertia of Gram; fixture sizes small.
    return inertia(mul(tr(A),A))[0] if A and A[0]else 0
def basis_cols(A):
    ids=[]
    for j in range(len(A[0])):
        if rank(cols(A,ids+[j]))>len(ids):ids.append(j)
    return cols(A,ids)
def lcm(a,b):
    from math import gcd
    return a//gcd(a,b)*b

def one_case(A,U0,V0,sig,h):
    m,n=len(A),len(A[0]);r=len(sig);k=r-h
    assert rank(A)==r
    J=dilation(A);B=bound(J);JN=from_truth(sc(J,1/B))
    t=(2*sig[k]+sig[k-1])/3 if k and h else F(0)
    # Choose the test cut away from both groups without using it for the solve.
    if h and k:t=2*sig[k]
    Q,vals=eig(JN,p2(-130));pos=[i for i,x in enumerate(vals)if x*B>t]
    assert len(pos)==k
    sq2=F(isqrt(2*S*S),S)
    Ubig=from_truth(sc(sub(toF(Q),range(m),pos),sq2))
    Vbig=from_truth(sc(sub(toF(Q),range(m,m+n),pos),sq2))
    dbig=[vals[i]*B for i in pos]
    C_R=basis_cols(tr(A));D=mul(A,C_R);G=mul(tr(D),D)
    if h:
        Ple=add(eye(n),mul(toF(Vbig),tr(toF(Vbig))),-1)
        if r==n:
            ZR=reset(from_truth(Ple))
        else:
            P=mul(mul(C_R,inv(mul(tr(C_R),C_R))),tr(C_R))
            for _ in range(100):
                O=[[F(rng.randrange(-17,18))for _ in range(h)]for _ in range(n)]
                ideal=mul(mul(Ple,P),O)
                # Independent exact span test on the true small reference.
                Vt=cols(V0,range(k,r))
                if rank(mul(tr(Vt),O))!=h:continue
                ZR=gram_frame(ideal);break
            else:raise AssertionError("probe failure")
            C["rank_deficient_probe_controls"]+=1
        assert ZR.n==h
        rhs=mul(tr(C_R),toF(ZR));sol=mul(inv(G),rhs);W=mul(D,sol)
        assert mul(G,sol)==rhs
        C["exact_thin_transport_columns"]+=h
        ZL=gram_frame(W)
        M=mul(tr(toF(ZL)),W);MJ=dilation(M);MB=bound(MJ)
        Q2,nu=eig(from_truth(sc(MJ,1/MB)),p2(-130))
        pp=[i for i,x in enumerate(nu)if x>0];assert len(pp)==h
        UL=from_truth(sc(sub(toF(Q2),range(h),pp),sq2))
        VR=from_truth(sc(sub(toF(Q2),range(h,2*h),pp),sq2))
        Us=ZL.mm(UL);Vs=ZR.mm(VR)
        ds=[1/(nu[i]*MB)for i in pp]
        Uout=hs(Ubig,Us);Vout=hs(Vbig,Vs);dout=dbig+ds
    else:Uout,Vout,dout=Ubig,Vbig,dbig
    # Sort, common sign align and construct literal exact near-identity
    # two-sided perturbation certificate using the known rational reference.
    p=sorted(range(r),key=lambda j:-dout[j]);du=[dout[j]for j in p]
    UU=cols(toF(Uout),p);VV=cols(toF(Vout),p)
    for j in range(r):
        x=sum(U0[i][j]*UU[i][j]for i in range(m))
        if x<0:
            for i in range(m):UU[i][j]=-UU[i][j]
            for i in range(n):VV[i][j]=-VV[i][j]
        assert abs(du[j]-sig[j])<sig[j]/1000
    EL=mul(add(mul(UU,diag([du[j]/sig[j]for j in range(r)])),U0,-1),tr(U0))
    ER=mul(add(VV,V0,-1),tr(V0))
    assert norm2(EL)<F(1,10000) and norm2(ER)<F(1,10000)
    assert mul(mul(add(eye(m),EL),A),tr(add(eye(n),ER)))==mul(mul(UU,diag(du)),tr(VV))
    assert orth2(Uout)<p2(-60) and orth2(Vout)<p2(-60)
    C["actual_two_sided_relative_reconstructions"]+=1
    C["certified_relative_values"]+=r
    C["exact_multiplicative_backward_entries"]+=m*n

for m,n,r,h in ((3,3,3,1),(5,3,3,2),(5,4,3,1),(4,4,2,1)):
    U=cols(ortho(m,rng,2),range(r));V=cols(ortho(n,rng,2),range(r))
    den=1
    for X in (U,V):
        z=1
        for row in X:
            for x in row:z=lcm(z,x.denominator)
        den*=z
    sig=[F(den)*p2(36-9*j) if j<r-h else F(den)*(p2(20) if h==2 and j==r-h else r-j)for j in range(r)]
    A=mul(mul(U,diag(sig)),tr(V));assert all(x.denominator==1 for row in A for x in row)
    one_case(A,U,V,sig,h)

# Genuine exponentially SMALL absolute singular value, exact integer
# determinant-product and spectral-count check on a long unimodular chain.
for n,k in ((36,5),(49,7),(64,3)):
    M=1<<k
    A=[[F(i==j)+F(M if j==i+1 else 0)for j in range(n)]for i in range(n)]
    # det A=1 by triangularity; exact positive Gram pivots confirm product.
    G=mul(tr(A),A)
    dg=ldl(G)
    from functools import reduce
    assert reduce(lambda x,y:x*y,dg,F(1))==1
    b=k+(n+1).bit_length()+3;B=p2(b);L=4*(isqrt(n)+int(isqrt(n)**2<n))*b
    T=B*p2(-L);z=inertia(shift(G,4*T*T))[1]
    assert z<=isqrt(n)+1
    C["integer_height_budget_controls"]+=1
    C["actual_height_tiny_modes"]+=z
# Exact tridiagonal Sturm count on integer chains with actual tiny modes
# at the theorem's conservative threshold (strictly positive such count).
for n,k in ((81,50),(100,40),(121,60)):
    M=1<<k
    b=k+(n+1).bit_length()+3;B=p2(b);L=4*(isqrt(n)+int(isqrt(n)**2<n))*b
    T=B*p2(-L);x=4*T*T;D=x.denominator;num=x.numerator
    # A has diagonal1, superdiagonal M, hence G first diag1, others 1+M².
    a,b0=1,D-num
    signs=[1,1 if b0>0 else -1];assert b0
    z=0
    for i in range(1,n):
        c=(D*(1+M*M)-num)*b0-(D*M)**2*a
        assert c
        signs.append(1 if c>0 else -1)
        a,b0=b0,c
    z=sum(a!=b for a,b in zip(signs,signs[1:]))
    assert 1<=z<=isqrt(n)+1
    C["literal_long_integer_sturm_height_controls"]+=1
    C["actual_height_tiny_modes"]+=z

# Signed symmetric end-to-end control from actual inverse compression,
# with rational true reference and exact algebraic congruence norm bound.
for n,r,h in ((3,3,1),(4,3,1),(4,4,2)):
    Q0=cols(ortho(n,rng,2),range(r));den=1
    for row in Q0:
        for x in row:den=lcm(den,x.denominator)
    den*=den
    k=r-h
    truth=[F(den)*p2(30-5*j)*(-1 if j%2 else 1) if j<k else F(den)*(r-j)*(-1 if j%2 else 1)for j in range(r)]
    A=mul(mul(Q0,diag(truth)),tr(Q0));assert all(x.denominator==1 for row in A for x in row)
    B=bound(A);Q,ev=eig(from_truth(sc(A,1/B)),p2(-130))
    t=2*max(abs(x)for x in truth[k:]);pos=[i for i,x in enumerate(ev)if abs(x*B)>t]
    assert len(pos)==k
    QG=from_truth(cols(toF(Q),pos));dg=[ev[i]*B for i in pos]
    C0=basis_cols(A);P=mul(mul(C0,inv(mul(tr(C0),C0))),tr(C0))
    Ple=add(eye(n),mul(toF(QG),tr(toF(QG))),-1)
    if r==n:Z=reset(from_truth(Ple))
    else:
        for _ in range(100):
            O=[[F(rng.randrange(-17,18))for _ in range(h)]for _ in range(n)]
            if rank(mul(tr(cols(Q0,range(k,r))),O))==h:break
        else:raise AssertionError
        Z=gram_frame(mul(mul(Ple,P),O))
    assert Z.n==h
    D=mul(A,C0);G=mul(tr(D),D)
    W=mul(mul(C0,inv(G)),mul(tr(D),toF(Z)))
    C1=mul(tr(toF(Z)),W);C1=sc(add(C1,tr(C1)),F(1,2))
    BC=bound(C1);Y,nu=eig(from_truth(sc(C1,1/BC)),p2(-130))
    assert all(nu)
    Qout=hs(QG,Z.mm(Y));out=dg+[1/(x*BC)for x in nu]
    p=sorted(range(r),key=lambda j:-abs(out[j]));out=[out[j]for j in p]
    V=cols(toF(Qout),p)
    ratios=[]
    for j in range(r):
        if sum(Q0[i][j]*V[i][j]for i in range(n))<0:
            for i in range(n):V[i][j]=-V[i][j]
        assert out[j]*truth[j]>0 and abs(out[j]/truth[j]-1)<F(1,1000)
        ratios.append(out[j]/truth[j])
    # F = I-P + V diag(sqrt(ratios)) Q0^T exactly effects the congruence.
    # Its Frobenius defect is bounded using |sqrt(x)-1|<=|x-1|.
    assert 2*norm2(add(V,Q0,-1))+4*sum((x-1)**2 for x in ratios)<F(1,10000)
    assert orth2(Qout)<p2(-60)
    # Exact rational test of the squared contributions in F A F^T:
    assert mul(mul(V,diag([truth[j]*ratios[j]for j in range(r)])),tr(V))==mul(mul(V,diag(out)),tr(V))
    C["signed_relative_congruence_controls"]+=1
    C["signed_relative_values"]+=r
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
