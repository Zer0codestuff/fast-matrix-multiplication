#!/usr/bin/env python3
"""Exact finite controls: Gaussian integer sign identities and literal rank excess.
No floating point or random Gaussian coupling; arithmetic is ints/Fraction only.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import random,json
rng=random.Random(202612281042)
counts={}
def bump(k,n=1):counts[k]=counts.get(k,0)+n
Z=(0,0);ONE=(1,0);II=(0,1)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,k):return (k*a[0],k*a[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def gs(xs):
    a=b=0
    for x,y in xs:a+=x;b+=y
    return a,b
def mm(A,B):
    return [[gs(mul(A[i][k],B[k][j]) for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]
def trans(A):return [list(row) for row in zip(*A)]
def flat(A):return [x for row in A for x in row]
def sq(a):return sum(dot(t,t) for t in a)
def randmat(m,n,beta):return [[(rng.randrange(-2,3),rng.randrange(-2,3) if beta==2 else 0)
                               for _ in range(n)] for _ in range(m)]
def scalemat(A,k):return [[scale(v,k) for v in row] for row in A]
def tr(A):return gs(A[j][j] for j in range(len(A)))
def project_scaled(H):
    K=len(H);t=tr(H)
    return [[add(scale(H[i][j],K),scale(t,-1) if i==j else Z)
             for j in range(K)] for i in range(K)]
def basis(K,beta):
    out=[]
    for i,j,b in product(range(K),range(K),range(beta)):
        A=[[Z]*K for _ in range(K)]
        A[i][j]=ONE if b==0 else II
        out.append(A)
    return out
def comb(xs,ws):
    return [gs(scale(x,w) for x,w in zip(row,ws)) for row in zip(*xs)]
def test_signs(K,beta,reps):
    Bs=basis(K,beta);B=len(Bs)
    flats=[flat(A) for A in Bs]
    for _ in range(reps):
        V=randmat(2,K,beta);W=randmat(3,K,beta)
        D=randmat(K,K,beta);D[-1][-1]=add(D[-1][-1],scale(tr(D),-1))
        assert tr(D)==Z
        dd=[sum(dot(a,b) for a,b in zip(flat(D),f)) for f in flats]
        ys=[flat(mm(mm(V,project_scaled(A)),trans(W))) for A in Bs]
        # Projected map is K times the traceless projection.
        normd=sum(x*x for x in dd);normy=sum(sq(y) for y in ys)
        assert normd==sq(flat(D))
        assert normy<=beta*K*K*sq(flat(V))*sq(flat(W))
        pair=normd*normy+2*sq(comb(ys,dd))-2*sum(x*x*sq(y) for x,y in zip(dd,ys))
        assert 0<=pair<=3*normd*normy
        # Exact identity by paired indices, independent implementation.
        quad=0
        for a,b in product(range(B),repeat=2):
            for c,e in product(range(B),repeat=2):
                if a^b^c^e: # fast rejection only; XOR zero not sufficient
                    continue
                if any([a,b,c,e].count(j)%2 for j in {a,b,c,e}):continue
                quad+=dd[a]*dd[b]*sum(dot(x,y) for x,y in zip(ys[c],ys[e]))
        assert quad==pair
        bump("paired_fourth_identities")
        # Literal complete sign enumerations where size is modest.
        if B<=9:
            total=0;mean=[Z]*(K*K)
            for sig in product((-1,1),repeat=B):
                alpha=sum(d*s for d,s in zip(dd,sig))
                val=comb(ys,sig)
                total+=alpha*alpha*sq(val)
                H=comb(flats,sig)
                mean=[add(x,scale(y,alpha)) for x,y in zip(mean,H)]
                bump("literal_complete_sign_vectors")
            assert total==(1<<B)*pair
            assert mean==[scale(x,1<<B) for x in flat(D)]
            bump("literal_covariance_identities")
        # Explicit D=−K/(K−ell)(S−ell I/K) diagonal exact projector.
        for ell in range(1,K//2+1):
            D0=[[(ell-K if i<ell else ell,0) if i==j else Z for j in range(K)] for i in range(K)]
            assert tr(D0)==Z
            assert sq(flat(D0))==ell*K*(K-ell)
            # M=I+D has diagonal 0 on S, K/(K-ell) off S.
            assert [[add(scale(ONE,K-ell) if i==j else Z,D0[i][j]) for j in range(K)] for i in range(K)]==[
                    [(K,0) if i==j and i>=ell else Z for j in range(K)] for i in range(K)]
            bump("projector_trace_norm_identities")
for K,beta,reps in [(2,1,7),(2,2,7),(3,1,6),(3,2,4),(4,1,5),(4,2,3)]:
    test_signs(K,beta,reps)
def rank(rows):
    A=[list(map(F,row)) for row in rows]
    if not A:return 0
    h=len(A);w=len(A[0]);r=0
    for j in range(w):
        p=next((k for k in range(r,h) if A[k][j]),None)
        if p is None:continue
        A[p],A[r]=A[r],A[p];v=A[r][j];A[r]=[a/v for a in A[r]]
        for k in range(r+1,h):
            if A[k][j]:
                v=A[k][j];A[k]=[a-v*b for a,b in zip(A[k],A[r])]
        r+=1
        if r==h:break
    return r
def vec(n,j):
    a=[0]*n;a[j]=1;return a
def school(a,c,K):
    return [(vec(a*c,i*c+j),vec(a*K,i*K+h),vec(c*K,j*K+h))
            for i,j,h in product(range(a),range(c),range(K))]
# Internal order (A, C, B): literal standard Strassen seven products.
def strassen():
    return [
      ([1,0,0,1],[1,0,0,1],[1,0,0,1]),
      ([0,0,1,1],[0,0,1,-1],[1,0,0,0]),
      ([1,0,0,0],[0,1,0,1],[0,1,0,-1]),
      ([0,0,0,1],[1,0,1,0],[-1,0,1,0]),
      ([1,1,0,0],[-1,1,0,0],[0,0,0,1]),
      ([-1,0,1,0],[0,0,0,1],[1,1,0,0]),
      ([0,1,0,-1],[1,0,0,0],[0,0,1,1])]
def checked_batch(shapes,K,schemes,mixed):
    offA=[0];offV=[0];offW=[0]
    for a,c in shapes:
        offA.append(offA[-1]+a*c);offV.append(offV[-1]+a*K);offW.append(offW[-1]+c*K)
    d,p,q=offA[-1],offV[-1],offW[-1]
    terms=[]
    for b,T in enumerate(schemes):
        for u,v,w in T:
            terms.append(([0]*offA[b]+u+[0]*(d-offA[b+1]),
                          [0]*offV[b]+v+[0]*(p-offV[b+1]),
                          [0]*offW[b]+w+[0]*(q-offW[b+1])))
    if mixed:
        u=[rng.randrange(-1,2) for _ in range(d)]
        v=[rng.randrange(-1,2) for _ in range(p)]
        w=[rng.randrange(-1,2) for _ in range(q)]
        terms += [(u,v,w),([-x for x in u],v,w)]
    # Literal all tensor coefficients; expected sparse ordinary product.
    target={(offA[b]+i*c+j,offV[b]+i*K+h,offW[b]+j*K+h)
            for b,(a,c) in enumerate(shapes)
            for i,j,h in product(range(a),range(c),range(K))}
    for a,i,j in product(range(d),range(p),range(q)):
        assert sum(u[a]*v[i]*w[j] for u,v,w in terms)==int((a,i,j) in target)
        bump("literal_tensor_coefficients")
    ys=[]
    for u,v,w in terms:
        y=[[K*vv*ww for ww in w] for vv in v]
        for b,(a,c) in enumerate(shapes):
            for i,j in product(range(a),range(c)):
                s=sum(v[offV[b]+i*K+h]*w[offW[b]+j*K+h] for h in range(K))
                for h in range(K):y[offV[b]+i*K+h][offW[b]+j*K+h]-=s
        ys.append([z for row in y for z in row])
    sy=rank(ys)
    assert sy<=len(terms)-d
    bump("rank_excess_bounds")
    # Arbitrary traceless test matrices; rank and exact contraction of K Y.
    E=[]
    for rep in range(3):
        L=[[rng.randrange(-3,4) for _ in range(K)] for _ in range(K)]
        L[-1][-1]-=sum(L[i][i] for i in range(K))
        cols=[]
        for (u,v,w),y in zip(terms,ys):
            col=[]
            for b,(a,c) in enumerate(shapes):
                for i,j in product(range(a),range(c)):
                    val=sum(v[offV[b]+i*K+h]*L[h][k]*w[offW[b]+j*K+k]
                            for h,k in product(range(K),repeat=2))
                    contracted=sum(y[(offV[b]+i*K+h)*q+offW[b]+j*K+k]*L[h][k]
                                   for h,k in product(range(K),repeat=2))
                    assert contracted==K*val
                    col.append(val);bump("traceless_residual_contractions")
            cols.append(col)
        assert rank(cols)<=sy
        E.extend(cols)
        assert rank(E)<=(rep+1)*sy
        bump("common_annihilator_dimension_checks")
checked_batch([(2,2)],2,[strassen()],False)
checked_batch([(2,2),(2,2)],2,[strassen(),strassen()],True)
checked_batch([(2,3),(3,1)],2,[school(2,3,2),school(3,1,2)],True)
checked_batch([(1,3),(2,2)],3,[school(1,3,3),school(2,2,3)],False)
# Exact parameter inequalities, no floating point sqrt.
for d in range(2,100):
    for s in range(1,d//2+1):
        m=d//(2*s)
        assert m*s<=F(d,2) and m>=F(d,4*s)
        for K in (2,3,4,5,7,9,16,31,64,127):
            ell=min(K//2,isqrt(m))
            B=F(4,ell+1)+F(12*ell,m)
            if K*K<=m:assert B*K<=20
            else:assert B*B*m<=400
            bump("exact_parameter_constant_checks")
# Literal exception orthogonality identity (realified complex pairing) and
# exact discrete quantile/constant ledger. The algebraic proof is in README.
for _ in range(24):
    u=[(rng.randrange(-3,4),rng.randrange(-3,4)) for i in range(5)]
    # For arbitrary x, y is scaled projection onto complement of conj(u).
    conj=[(a,-b) for a,b in u]
    norm=sq(u)
    if not norm:continue
    x=[(rng.randrange(-3,4),rng.randrange(-3,4)) for i in range(5)]
    ux=gs(mul(a,b) for a,b in zip(u,x))
    y=[add(scale(a,norm),scale(mul(b,ux),-1)) for a,b in zip(x,conj)]
    assert gs(mul(a,b) for a,b in zip(u,y))==Z
    bump("complex_exception_orthogonality")
for d in range(2,70):
    for h in range(d):
        t=d-h
        for s in range(1,t//2+1):
            m=t//(2*s)
            assert d-h-m*s>=F(t,2) and m>=F(t,4*s)
            assert d+s-h==t+s<=F(3*t,2)
            bump("exact_exception_budget_checks")
# theta=1/2 exact integer ceil(sqrt(ds)) count; if s=o(d) then t/d tends 0.
for d in (128,512,1024,4096,65536):
    for s in (1,2,4,8,16):
        if 4*s>=d:continue
        t=isqrt(d*s);t+=int(t*t<d*s);h=d-t
        assert t*t>=d*s and (t-1)*(t-1)<d*s
        assert t>=2*s and d+s-h<=F(3*t,2)
        bump("exact_tail_quantile_checks")

# Exact single-term sensitivity with conjugate-aligned *unnormalized* inputs.
# A squared-norm ratio avoids all square roots or rounding-model simulation.
for beta in (1,2):
    for _ in range(20):
        u=flat(randmat(2,3,beta));v=flat(randmat(3,2,beta));w=flat(randmat(2,2,beta))
        nu,nv,nw=sq(u),sq(v),sq(w)
        if not (nu and nv and nw):continue
        A=[(a,-b) for a,b in u];B=[(a,-b) for a,b in v]
        ua=gs(mul(x,y) for x,y in zip(u,A));vb=gs(mul(x,y) for x,y in zip(v,B))
        assert ua==(nu,0) and vb==(nv,0)
        # δ=1/7, track the numerator exactly, squared division explicitly.
        E_num=[mul(mul(ua,vb),x) for x in w]
        assert F(sq(E_num),49*nu*nv)==F(nu*nv*nw,49)
        bump("exact_single_slot_perturbation_norm_ratios")

# Robust residual splitting controls: exact complex rational matrices and
# singular spaces with explicitly known singular values (no numerical SVD).
def adj(A):return [[(a,-b) for a,b in row] for row in trans(A)]
def madd(A,B):return [[add(a,b) for a,b in zip(aa,bb)] for aa,bb in zip(A,B)]
def msub(A,B):return madd(A,scalemat(B,-1))
def eye(k):return [[ONE if i==j else Z for j in range(k)] for i in range(k)]
def diagonal(vals,rows=None,cols=None):
    rows=len(vals) if rows is None else rows;cols=len(vals) if cols is None else cols
    return [[(vals[i],0) if i==j and i<len(vals) else Z for j in range(cols)] for i in range(rows)]
def unitary(k,beta,ij):
    Q=eye(k)
    for i,j in ij:
        c=F(3,5);s=F(4,5);R=eye(k)
        R[i][i]=R[j][j]=(c,0)
        if beta==1:R[i][j]=(s,0);R[j][i]=(-s,0)
        else:R[i][j]=R[j][i]=(0,s)
        Q=mm(Q,R)
        assert mm(Q,adj(Q))==eye(k) and mm(adj(Q),Q)==eye(k)
    return Q
def rank_complex(M):
    # Rank of realification = 2 complex rank; all Gaussian rationals.
    u=len(M);v=len(M[0])
    R=[[0]*(2*v) for _ in range(2*u)]
    for i,j in product(range(u),range(v)):
        a,b=M[i][j];R[i][j]=a;R[i][j+v]=-b;R[i+u][j]=b;R[i+u][j+v]=a
    val=rank(R);assert val%2==0
    return val//2
def ceil_root(q):
    assert q>=0
    t=isqrt(q.numerator//q.denominator)
    return t+int(F(t*t)<q)
def check_residual_fixture(d,r,K,beta):
    root=isqrt(K);assert root*root==K
    eps=F(1,2);eta=max(1,r-d,ceil_root(eps*eps*d*r/K))
    tau2=(1-eps)**2*eta/r
    # Deliberately include small positive singular directions, plus large ones.
    sig=[F(K,4)]+[F(2*K)]*(d-1)
    if d<6:sig[0]=K
    target=F(3,5)*root;err_y=F(1,4)*root
    U0=diagonal(sig,d,r);X0T=diagonal([target/v for v in sig],r,d)
    assert sq(flat(X0T))<=F(r,K)
    M0=mm(U0,X0T);EX0=msub(M0,scalemat(eye(d),root))
    p=d+2
    Y0T=[[(err_y/sig[i],0) if i<d and j==i else
                 (rng.randrange(-2,3),rng.randrange(-2,3) if beta==2 else 0) if i>=d else Z
           for j in range(p)] for i in range(r)]
    EY0=mm(U0,Y0T)
    # Exact combined residual operator norm: a scalar diagonal row Gram.
    assert mm(EX0,adj(EX0))==scalemat(eye(d),(target-root)**2)
    assert mm(EY0,adj(EY0))==scalemat(eye(d),err_y**2)
    assert (target-root)**2+err_y**2<=eps*eps*K
    L=unitary(d,beta,[(0,d-1),(0,1)])
    Q=unitary(r,beta,[(0,r-1),(0,1),(1,r-2)])
    U=mm(mm(L,U0),adj(Q));XT=mm(mm(Q,X0T),adj(L));YT=mm(Q,Y0T)
    assert mm(U,XT)==mm(mm(L,M0),adj(L))
    EX=msub(mm(U,XT),scalemat(eye(d),root));EY=mm(U,YT)
    assert sq(flat(XT))==sq(flat(X0T))
    assert mm(EX,adj(EX))==scalemat(eye(d),(target-root)**2)
    assert mm(EY,adj(EY))==scalemat(eye(d),err_y**2)
    assert sum(1/(v*v) for v in sig)<=F(r,K*K)/(1-eps)**2
    good=[int(v*v>=tau2*K*K) for v in sig]+[0]*(r-d)
    cut=d-sum(good);assert cut<=eta; bump("discarded_singular_direction_checks")
    if cut:bump("nonempty_truncation_controls")
    R=mm(mm(Q,diagonal(good)),adj(Q))
    assert R==adj(R) and mm(R,R)==R
    YgT=mm(R,YT);Y=trans(YT);Yg=trans(YgT);Yl=msub(Y,Yg)
    assert Yg==mm(Y,trans(R))
    assert rank_complex(Yl)<=r-sum(good)<=r-d+eta
    assert sq(flat(Yg))<=sq(flat(EY))/(tau2*K*K)<=eps*eps*d/(tau2*K)
    bump("exact_complex_robust_split_controls")
for beta in (1,2):
    for d,r,K in [(3,4,4),(8,10,4),(7,9,9),(5,5,4)]:
        check_residual_fixture(d,r,K,beta)
# Second-moment equivalence exact for arbitrary complex matrix coefficient
# slice, using *all* sign vectors (no actual stochastic rounding).
for beta,m,n in [(1,3,4),(2,2,4),(2,3,3),(1,5,5)]:
    A=randmat(m,n,beta)
    total=0
    for sig in product((-1,1),repeat=n):
        val=mm(A,[[ (s,0) ] for s in sig])
        total+=sq(flat(val))
        bump("literal_isotropic_sign_accuracy_controls")
    assert total==(1<<n)*sq(flat(A))
# Analytic robust parameter ledger exhaustively tested on rational parameters.
for d in range(2,35):
    for s in range(d//2+1):
        r=d+s
        for K in (2,3,4,7,16,63,128):
            for eps in (F(0),F(1,17),F(1,4),F(1,2)):
                eta=max(1,s,ceil_root(eps*eps*d*r/K))
                assert eta>=s and eta*eta>=eps*eps*d*r/K
                for t in (1,(d+1)//2,d):
                    h=d-t
                    if t>=4*eta:
                        m=t//(4*eta)
                        assert m>=F(t,8*eta) and t-2*m*eta>=F(t,2)
                        ell=min(K//2,isqrt(m))
                        assert ell*ell<=m and ell>=1
                        # Use ell*F_m<=m to avoid irrational sqrt.
                        assert F(24)*eps*eps*m*d*r/((1-eps)**2*eta*K*(r-h))<=24
                        # exact squared bound converting F_m≥F(t)/sqrt(8).
                        assert min(K*K,m)*8>=min(K*K,F(t,eta))
                    else:
                        assert min(K*K,F(t,eta))<=4
                    if t>=2 and s<=t:
                        h_prime=t//2;t_prime=t-h_prime
                        assert h_prime>=F(t,3) and t_prime+s<=3*t_prime
                        assert max(F(1),min(K*K,F(t_prime,eta)))*2>=max(F(1),min(K*K,F(t,eta)))
                    bump("exact_robust_parameter_ledger")

print(json.dumps(counts,sort_keys=True,indent=2))
