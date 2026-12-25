#!/usr/bin/env python3
"""Exact rational and actual bounded dyadic local eigensolver controls for RRD."""
from pathlib import Path
src=Path(__file__).with_name("hermitian_exact_source.py").read_text()
base=src.split("rng=random.Random(202612251409)",1)[0]
KERNEL={}
exec(compile(base,"bounded-hermitian-kernel","exec"),KERNEL)
lsrc=Path(__file__).with_name("hermitian_linear_source.py").read_text()
# Reuse only independently frozen local reset / full spectral definitions.
extra=lsrc.split("extra=r'''",1)[1].split("rng=random.Random(999123+LOGTOL)",1)[0]
exec(compile(extra,"bounded-linear-reset-kernel","exec"),KERNEL)
for _name in ("F","Mat","C","S","isqrt","random","json","sqrt_two_int","from_truth","finite_local","ceil_log2","hs","recon2","orth2","ze","eye","mul","tr"):
    globals()[_name]=KERNEL[_name]

EPS=F(1,100); HTH=F(1,512); TAU=F(1,1<<25); PW=1<<65
rng=random.Random(202612251439)

def p2(i):return F(1<<i) if i>=0 else F(1,1<<(-i))
def binade(x):
    x=abs(F(x));assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e):e-=1
    assert p2(e)<=x<2*p2(e)
    return p2(e)
def diag(d):return [[d[a] if a==b else F(0) for b in range(len(d))] for a in range(len(d))]
def sub(A,I,J):return [[A[a][b] for b in J] for a in I]
def add(A,B,c=1):return [[x+c*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(A,x):return [[x*y for y in row] for row in A]
def norm2(A):return sum(x*x for row in A for x in row)
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def vnorm(x):return sum(a*a for a in x)
def inv(A):
    n=len(A)
    if not n:return []
    H=[row[:] + eye(n)[i] for i,row in enumerate(A)]
    for k in range(n):
        q=next(j for j in range(k,n) if H[j][k])
        H[k],H[q]=H[q],H[k]
        d=H[k][k];H[k]=[x/d for x in H[k]]
        for j in range(n):
            if j!=k:
                x=H[j][k]
                if x:H[j]=[a-x*b for a,b in zip(H[j],H[k])]
    return [row[n:] for row in H]
def ldl(A):
    n=len(A);L=eye(n);d=[]
    for j in range(n):
        z=A[j][j]-sum(L[j][k]**2*d[k] for k in range(j))
        assert z
        d.append(z)
        for i in range(j+1,n):
            L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*d[k] for k in range(j)))/z
    assert mul(mul(L,diag(d)),tr(L))==A
    return L,d
def inertia(A):
    # Exact congruence with 1x1 pivots, or 2x2 zero-diagonal offdiag pivot.
    n=len(A)
    if not n:return (0,0,0)
    i=next((i for i in range(n) if A[i][i]),None)
    if i is not None:
        p=A[i][i];I=[j for j in range(n) if j!=i]
        B=[[A[j][k]-A[j][i]*A[i][k]/p for k in I]for j in I]
        r=inertia(B)
        return (r[0]+(p>0),r[1]+(p<0),r[2])
    ij=next(((i,j)for i in range(n)for j in range(i+1,n)if A[i][j]),None)
    if ij is None:return (0,0,n)
    i,j=ij;p=A[i][j];I=[k for k in range(n) if k not in ij]
    B=[[A[k][l]-(A[k][i]*A[j][l]+A[k][j]*A[i][l])/p for l in I]for k in I]
    r=inertia(B);return r[0]+1,r[1]+1,r[2]
def npos(J,M,t,sgn=1):return inertia(add(sc(J,sgn),M,-t))[0]
def bd_r(A,B):
    return [row+[F(0)]*len(B) for row in A]+[[F(0)]*len(A)+row for row in B]
def perm(A,I):return sub(A,I,I)
def toF(A):return [[F(x,S) for x in row]for row in A.r]
def mnorm2(A):
    return F(sum(A.r[i][j]**2+A.gi(i,j)**2 for i in range(A.m)for j in range(A.n)),S*S)
def actual_bound(H):
    maxrow=max((sum(abs(x) for x in row) for row in H.r),default=0)
    if H.i is not None:maxrow+=max(sum(abs(x)for x in row)for row in H.i)
    x=max(F(1),F(maxrow,S));return p2(ceil_log2(x)+1)

def bounded_inverse(H):
    # Literal Newton--Schulz residual loop, exact rounded matrix products.
    n=H.n;GAM=actual_bound(H);G=H.scale(1/GAM).sym()
    X=Mat.eye(n);I=Mat.eye(n)
    for it in range(320):
        res=I.ax(G.mm(X),-1)
        if mnorm2(res)<=p2(-180):break
        X=X.scale(2).ax(X.mm(G).mm(X),-1).sym()
    else:raise AssertionError("bounded inverse residual not reached")
    C['bounded_inverse_calls']+=1;C['bounded_inverse_iterations']+=it
    return X.scale(1/GAM)
def bounded_chol(H):
    n=H.n
    if n==0:return Mat(0,0)
    if n==1:
        assert H.r[0][0]>0
        return Mat.eye(1,isqrt(H.r[0][0]*S))
    k=n//2
    A=H.subblock(0,k,0,k);B=H.subblock(0,k,k,n);D=H.subblock(k,n,k,n)
    R=bounded_chol(A)
    X=R.mm(bounded_inverse(R.adj().mm(R).sym())).mm(B)
    T=bounded_chol(D.ax(X.adj().mm(X),-1).sym())
    rr=[R.r[i]+X.r[i] for i in range(k)]+[[0]*k+row for row in T.r]
    assert R.i is None and X.i is None and T.i is None
    W=Mat(n,n,rr)
    assert norm2(add(mul(tr(toF(W)),toF(W)),toF(H),-1))<=p2(-140)
    C['bounded_cholesky_blocks']+=1
    return W
def inverse_R(R):
    return bounded_inverse(R.adj().mm(R).sym()).mm(R.adj())

def eig_local(J,R,W,c):
    RR=R.subblock(min(W),max(W)+1,min(W),max(W)+1)
    assert W==list(range(min(W),max(W)+1))
    RI=inverse_R(RR)
    AW=RI.adj().mm(from_truth(sc(sub(J,W,W),1/c))).mm(RI).sym()
    # Actual certified ordinary bound from stored row sums instead of huge loose P/a.
    B=actual_bound(AW);small=AW.scale(1/B)
    Q,d,gs,ret=finite_local(small,TAU/(8*B))
    vals=[x*B*c for x in d]
    C['actual_window_eigensolvers']+=1
    return Q,vals

def pencil(J,M,blocks):
    N=len(J)
    # Blocks sorted by scale, with metadata for sign counts.
    blocks=sorted(blocks,key=lambda t:t[1])
    I=[i for inds,d,signs in blocks for i in inds]
    J0=perm(J,I);M0=perm(M,I)
    bl=[];at=0
    for inds,d,signs in blocks:
        bl.append((list(range(at,at+len(inds))),d,signs));at+=len(inds)
    assert at==N
    R=bounded_chol(from_truth(M0));RF=toF(R)
    assert norm2(add(mul(tr(RF),RF),M0,-1))<=p2(-140)
    RI=inverse_R(R)
    cache={}
    def window(c):
        if c in cache:return cache[c]
        W=[i for ids,d,signs in bl if d and c/PW<=d<=c*PW for i in ids]
        HH=[sign for ids,d,signs in bl if d>c*PW for sign in signs]
        WW=[sign for ids,d,signs in bl if d and c/PW<=d<=c*PW for sign in signs]
        assert W
        Q,v=eig_local(J0,R,W,c)
        cache[c]=(W,HH,WW,Q,v)
        C['window_coordinate_appearances']+=len(W)
        return cache[c]
    estimates={}
    for sg in (-1,1):
        mags=sorted((d for ids,d,signs in bl for sign in signs if sign==sg),reverse=True)
        vals=[]
        for j,x in enumerate(mags):
            c=binade(x)
            W,HH,WW,Q,v=window(c)
            order=sorted(range(len(v)),key=lambda i:sg*v[i],reverse=True)
            ordj=j-HH.count(sg)
            assert 0<=ordj<WW.count(sg)
            lam=sg*v[order[ordj]]
            assert lam>0
            vals.append(lam)
        estimates[sg]=sorted(vals)
        # Exact full pencil inertia verifies relative magnitudes in sorted order.
        for j,lam in enumerate(reversed(estimates[sg])):
            assert npos(J0,M0,lam*(1-EPS/8),sg)>=j+1
            assert npos(J0,M0,lam*(1+EPS/8),sg)<=j
            C['relative_inertia_ordinals']+=1
    clusters=[]
    for sg in (-1,1):
        vals=estimates[sg];start=0
        while start<len(vals):
            en=start+1
            while en<len(vals) and vals[en]<=vals[en-1]*(1+HTH):en+=1
            l,u=vals[start],vals[en-1]
            c=binade(l); W,HH,WW,Q,v=window(c)
            lo,hi=l*(1-HTH/4),u*(1+HTH/4)
            sel=[i for i,z in enumerate(v) if lo<sg*z<hi]
            assert len(sel)==en-start
            assert npos(J0,M0,lo,sg)-npos(J0,M0,hi,sg)==len(sel)
            # Exact local Schur pencil cut-gap no ordinal crossing: from exact
            # metric Schur, no ordinary rounded local eigensolve used here.
            Low=list(range(min(W)))
            S0=sub(M0,W,W)
            if Low:
                S0=add(S0,mul(mul(sub(M0,W,Low),inv(sub(M0,Low,Low))),sub(M0,Low,W)),-1)
            for t in (lo,hi):
                gap=HTH*c/128
                assert npos(sub(J0,W,W),S0,t-gap,sg)==npos(sub(J0,W,W),S0,t+gap,sg)
                assert npos(J0,M0,t-gap,sg)==npos(J0,M0,t+gap,sg)
                C['exact_buffered_cut_gaps']+=1
            Y=Mat(N,len(sel))
            for a,i in enumerate(W):
                for b,j in enumerate(sel):
                    Y.r[i][b]=Q.r[a][j]
            clusters.append((sg,start,en,l,Y,W,S0,c))
            C['actual_cluster_windows']+=1
            start=en
    return J0,M0,I,R,RI,clusters,estimates

# Known rational eigenvectors, large signed scalar separations and nontrivial
# bounded metric couplings. Rational pivot scales used only in these exact tests.
for exps,sgs in [([-360,-180,0,180,360],[1,-1,1,-1,1]),
                 ([-240,-220,-1,0,230],[1,1,-1,-1,1]),
                 ([-300,-100,-90,100],[1,-1,1,1])]:
    n=len(exps);lam=[p2(e)*sg for e,sg in zip(exps,sgs)];Q=eye(n)
    for i in range(n-1):
        t=abs(lam[i]/lam[i+1])/4
        cs=(1-t*t)/(1+t*t);sn=2*t/(1+t*t)
        G=eye(n);G[i][i]=G[i+1][i+1]=cs;G[i][i+1]=-sn;G[i+1][i]=sn
        Q=mul(Q,G)
    A=mul(mul(Q,diag(lam)),tr(Q));L,d=ldl(A)
    R0=tr(inv(L));M=mul(tr(R0),R0);J=diag(d)
    assert mul(mul(tr(R0),A),R0)==J
    out=pencil(J,M,[([j],abs(d[j]),[1 if d[j]>0 else -1])for j in range(n)])
    J0,M0,permI,R,RI,clusters,est=out
    # In these increasing, widely separated exact Cholesky test cases no reordering.
    assert permI==list(range(n)), permI
    assert norm2(add(toF(R),R0,-1))<=p2(-130)
    for sg in (-1,1):
        ids=sorted((i for i,v in enumerate(lam)if sg*v>0),key=lambda j:sg*lam[j])
        for a,b in zip(est[sg],(sg*lam[j]for j in ids)):assert abs(a/b-1)<=EPS/8
        for branch_sign,i,j,mu,Y,W,S0,c in clusters:
            if branch_sign!=sg:continue
            idx=ids[i:j]
            P=[[sum(Q[a][l]*Q[b][l]for l in idx)for b in range(n)]for a in range(n)]
            assert recon2(Y,Y,[(F(1),F(0))]*len(idx),P,ze(n,n))<=F(1,10**9)
            # Literal exact vector localization and shifted relative residual.
            RWW=sub(R0,W,W);AI=inv(RWW)
            AW=mul(mul(tr(AI),sub(J,W,W)),AI)
            for l in idx:
                y=[Q[a][l]for a in range(n)]
                x=mv(inv(R0),y)
                v=mv(RWW,[x[a]for a in W])
                pad=[F(0)]*n
                for a,p in zip(W,v):pad[a]=p
                # Loose exact upper guards; fixture metric norm and inverse Frobenius
                # remain tiny despite hundreds of bits of J scale spread.
                K=max(F(2),F(isqrt(int(norm2(M)))+2),F(isqrt(int(norm2(inv(M))))+2))
                Dlt=F(256)*K**4/PW
                assert vnorm([a-b for a,b in zip(y,pad)])<=Dlt**2
                rv=[a-lam[l]*b for a,b in zip(mv(AW,v),v)]
                assert vnorm(rv)<=Dlt**2*lam[l]**2*vnorm(v)
                C['exact_relative_local_vector_residuals']+=1
            C['known_scalar_cluster_projectors']+=1
    C['known_coupled_signed_pencils']+=1

# Actual dyadic paired RRDs with exact thin dyadic singular frames.
def had(n):
    assert n%4==0
    H=[[F(0)]*n for _ in range(n)]
    for k in range(0,n,4):
        for a in range(4):
            for b in range(4):H[k+a][k+b]=F((-1)**((a&b).bit_count()),2)
    return H
def rotate_rows(H,rng):
    ix=list(range(len(H)));rng.shuffle(ix)
    return [[x*((-1)**(a%3==0)) for x in H[i]]for a,i in enumerate(ix)]
for m,n,exps in [(4,4,[-220,0,0,220]),(8,4,[-280,-270,0,270]),(8,8,[-260,-260,-12,0,245,245])]:
    r=len(exps);sig=[p2(e) for e in exps]
    U=[row[:r]for row in rotate_rows(had(m),rng)]
    V=[row[:r]for row in rotate_rows(had(n),rng)]
    T=eye(r)
    for a in range(r):
        for b in range(a):
            if (a+b)%2:T[a][b]=F(1,4) if (a+b)%3 else F(-1,4)
    SS=mul(mul(diag(sig),tr(inv(T))),diag([1/x for x in sig]))
    X=mul(U,T);Y=mul(V,SS)
    assert mul(mul(X,diag(sig)),tr(Y))==mul(mul(U,diag(sig)),tr(V))
    GX=mul(tr(X),X);GY=mul(tr(Y),Y)
    GXi,GYi=inv(GX),inv(GY)
    Metric=bd_r(GXi,GYi)
    J=[[F(0)]*(2*r)for _ in range(2*r)]
    for i,d in enumerate(sig):J[i][r+i]=J[r+i][i]=d
    out=pencil(J,Metric,[([i,r+i],d,[-1,1]) for i,d in enumerate(sig)])
    J0,M0,permI,R,RI,clusters,est=out
    BX=mul(X,GXi);BY=mul(Y,GYi)
    B=[[F(0)]*(2*r)for _ in range(m+n)]
    for i in range(m):
        for j in range(r):B[i][j]=BX[i][j]
    for i in range(n):
        for j in range(r):B[m+i][r+j]=BY[i][j]
    assert mul(tr(B),B)==Metric
    BM=from_truth(sub(B,list(range(m+n)),permI))
    outU=[];outV=[];mus=[];exactU1=[];exactV1=[]
    for a,b in zip(est[1],sig):assert abs(a/b-1)<=EPS/8
    for sg,i,j,mu,W,_,_,_ in clusters:
        if sg!=1:continue
        Z=BM.mm(RI.mm(W))
        UL=Z.subblock(0,m,0,j-i).scale(F(sqrt_two_int,S))
        VR=Z.subblock(m,m+n,0,j-i).scale(F(sqrt_two_int,S))
        assert orth2(UL)<=F(1,10**12) and orth2(VR)<=F(1,10**12)
        pu=[[sum(U[a][k]*U[b][k]for k in range(i,j))for b in range(m)]for a in range(m)]
        pv=[[sum(V[a][k]*V[b][k]for k in range(i,j))for b in range(n)]for a in range(n)]
        assert recon2(UL,UL,[(F(1),F(0))]*(j-i),pu,ze(m,m))<=F(1,10**10)
        assert recon2(VR,VR,[(F(1),F(0))]*(j-i),pv,ze(n,n))<=F(1,10**10)
        # Coupled rotations: U_true(C)* Uhat ~= V_true(C)* Vhat, not only
        # independent left/right subspace checks.
        AU=mul(tr(sub(U,list(range(m)),list(range(i,j)))),toF(UL))
        AV=mul(tr(sub(V,list(range(n)),list(range(i,j)))),toF(VR))
        assert norm2(add(AU,AV,-1))<=F(1,10**10)
        # Exact rational near-common rotation: the left projected factor AU
        # and its inverse transpose on the right cancel the constant cluster
        # magnitude exactly, avoiding any irrational reference polar in the
        # literal multiplicative backward certificate.
        Ui=sub(U,list(range(m)),list(range(i,j)));Vi=sub(V,list(range(n)),list(range(i,j)))
        exactU1.append(mul(Ui,AU));exactV1.append(mul(Vi,inv(tr(AU))))
        assert all(abs(mu/sig[k]-1)<=EPS/8 for k in range(i,j))
        C['paired_matched_frame_clusters']+=1
        outU.append(UL);outV.append(VR);mus.extend([mu]*(j-i))
    Ul=hs(*outU);Vr=hs(*outV)
    assert orth2(Ul)<=F(1,10**10) and orth2(Vr)<=F(1,10**10)
    # Actual exact multiplicative backward certificate for the computed outputs.
    U1=[sum((X[i]for X in exactU1),[])for i in range(m)]
    V1=[sum((X[i]for X in exactV1),[])for i in range(n)]
    Dmu=diag(mus);A0=mul(mul(U,Dmu),tr(V));A=mul(mul(U,diag(sig)),tr(V))
    assert mul(mul(U1,Dmu),tr(V1))==A0
    E0=mul(mul(U,diag([mus[k]/sig[k]-1 for k in range(r)])),tr(U))
    assert mul(add(eye(m),E0),A)==A0
    FL=mul(add(toF(Ul),U1,-1),mul(inv(mul(tr(U1),U1)),tr(U1)))
    FR=mul(add(toF(Vr),V1,-1),mul(inv(mul(tr(V1),V1)),tr(V1)))
    EL=add(mul(add(eye(m),FL),add(eye(m),E0)),eye(m),-1)
    assert norm2(EL)<=EPS**2 and norm2(FR)<=EPS**2
    assert mul(mul(add(eye(m),EL),A),tr(add(eye(n),FR)))==mul(mul(toF(Ul),Dmu),tr(toF(Vr)))
    C['literal_relative_diagonal_backward_identities']+=1
    C['actual_exact_multiplicative_backward_certificates']+=1
    C['actual_dyadic_rrd_svds']+=1

# Relative-Loewner transfer of perturbed positive scales and bounded SPD core.
for n in (3,5,7):
    G=[[F((a+b)%3-1,8) for b in range(n)]for a in range(n)]
    Core=add(eye(n),mul(tr(G),G))
    d=[p2(150*i-300)for i in range(n)]
    near=[x*(1+F((-1)**i,1<<18)) for i,x in enumerate(d)]
    Core2=add(Core,sc(eye(n),p2(-18)))
    H=mul(mul(diag(d),Core),diag(d))
    H2=mul(mul(diag(near),Core2),diag(near))
    eps0=p2(-12)
    assert inertia(add(H2,sc(H,1-eps0),-1))[1]==0
    assert inertia(add(sc(H,1+eps0),H2,-1))[1]==0
    C['exact_scaled_core_loewner_transfers']+=1

print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
