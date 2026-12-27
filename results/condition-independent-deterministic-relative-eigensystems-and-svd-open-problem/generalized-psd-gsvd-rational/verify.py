#!/usr/bin/env python3
"""Actual Gaussian-rational metric, projector, bridge, GSVD and inverse checks.
Small powers directly check the matrix sign formula; full physical spectral
banks use known spectra and exact scalar guards (not the conservative
production degree). All greedy choices and rotations are on actual entries."""
from sympy.polys.domains import QQ_I as K, QQ
import json
from math import prod
cnt={k:0 for k in ('metric_gram_prefix','spd_bordering','metric_inertia','metric_lanczos','literal_filter','taper_cells','metric_greedy','weighted_leakage','global_orthogonality','graph_components','bridge_edges','bridge_rescale','bridge_dyadic_steps','component_pinching','metric_rotations','complex_rotations','actual_cell_decrease','generalized_final_loewner','exact_kernels','pair_odds','pair_loewner','pair_exact_sum','all_shift_inverse','physical_factor_orth','right_actions','whitened_adjoint_actions','actual_cs','signed_barrier_cells')}
def z(x=0): return K(QQ(x),0)
def cj(x): return K(x.x,-x.y)
def rr(x): assert not x.y; return x.x
def sq(x): return rr(x*cj(x))
def eye(n): return [[z(int(i==j))for j in range(n)]for i in range(n)]
def dg(a): return [[z(a[i])if i==j else z()for j in range(len(a))]for i in range(len(a))]
def star(A): return [list(map(cj,c))for c in zip(*A)]
def add(A,B): return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A): return [[z(c)*x for x in a]for a in A]
def scale(c,A): return [[c*x for x in a]for a in A]
def sub(A,B): return add(A,sc(-1,B))
def mul(A,B): return [[sum((x*y for x,y in zip(a,b)),z())for b in zip(*B)]for a in A]
def zero(A): return all(not x for a in A for x in a)
def col(A,i): return [[a[i]]for a in A]
def cat(cols,n): return [[B[i][0]for B in cols]for i in range(n)]
def select(A,ix): return [[a[i]for i in ix]for a in A]
def dot(a,b,M): return mul(mul(star(a),M),b)[0][0]
def norm2(a,M): return rr(dot(a,a,M))
def tr(A): return sum((A[i][i]for i in range(len(A))),z())
def inv(A):
    n=len(A); T=[a[:]+b[:] for a,b in zip(A,eye(n))]
    for j in range(n):
        p=next(i for i in range(j,n)if T[i][j]); T[j],T[p]=T[p],T[j]
        v=T[j][j]; T[j]=[x/v for x in T[j]]
        for i in range(n):
            if i!=j:
                v=T[i][j]; T[i]=[x-v*y for x,y in zip(T[i],T[j])]
    return [a[n:]for a in T]
def powmat(A,d):
    B=eye(len(A))
    while d:
        if d&1:B=mul(B,A)
        d//=2
        if d:A=mul(A,A)
    return B
def psd(A):
    assert A==star(A); A=[a[:]for a in A]; n=len(A)
    for k in range(n):
        d=rr(A[k][k]); assert d>=0
        if not d: assert all(not A[i][k]for i in range(k+1,n))
        else:
            for i in range(k+1,n):
                for j in range(k+1,n): A[i][j]-=A[i][k]*A[k][j]/z(d)
    return True
def inertia(A):
    assert A==star(A); A=[a[:]for a in A]; pos=neg=zer=0
    while A:
        n=len(A); p=next((i for i in range(n)if rr(A[i][i])),None)
        if p is not None:
            v=rr(A[p][p]); pos+=int(v>0); neg+=int(v<0); ix=[i for i in range(n)if i!=p]
            A=[[A[i][j]-A[i][p]*A[p][j]/z(v)for j in ix]for i in ix]
        else:
            pa=next(((i,j)for i in range(n)for j in range(i+1,n)if A[i][j]),None)
            if pa is None:zer+=n; break
            p,q=pa; ix=[i for i in range(n)if i not in pa]; pos+=1;neg+=1
            A=[[A[i][j]-A[i][p]*A[q][j]/A[q][p]-A[i][q]*A[p][j]/A[p][q]for j in ix]for i in ix]
    return (pos,neg,zer)
def proj(B,M):
    n=len(M)
    if not B[0]:return sc(0,eye(n))
    BtM=mul(star(B),M)
    return mul(mul(B,inv(mul(BtM,B))),BtM)
def res(b,orig,M):
    if not orig:return b
    return sub(b,mul(proj(cat(orig,len(M)),M),b))
def gs(orig,M,omit_zero=False):
    bank=[]; success=[]
    for b in orig:
        v=res(b,success,M)
        if omit_zero and zero(v):continue
        assert norm2(v,M)>0
        for w in bank:assert not dot(w,v,M)
        cnt['metric_gram_prefix']+=len(bank)+1
        bank.append(v);success.append(b)
    return bank
def unitrot(n,i,j,t,phase):
    G=eye(n); c=z((1-t*t)/(1+t*t)); s=z(2*t/(1+t*t))
    G[i][i]=G[j][j]=c;G[i][j]=-s*cj(phase);G[j][i]=s*phase
    assert mul(star(G),G)==eye(n);return G
def basis(n,cf):
    U=eye(n); ph=K(QQ(3,5),QQ(4,5))if cf else z(1)
    for i in range(n-1):U=mul(U,unitrot(n,i,i+1,QQ(i+1,i+5),ph))
    return U
def dyroot(x,bits=60):
    assert x>=0; d=1<<bits; l=0; h=32*d
    assert QQ(h*h,d*d)>=x
    while h-l>1:
        m=(h+l)//2
        if QQ(m*m,d*d)<=x:l=m
        else:h=m
    return QQ(l,d)
def roundq(x,bits=42):
    d=1<<bits; return QQ((x.numerator*d)//x.denominator,d)
def local_jacobi(A,M,vs,s,groot,eps):
    n=len(M); m=len(vs); W=cat(vs,n); g=[norm2(v,M)/groot for v in vs]
    H=sc(1/groot,mul(mul(star(W),A),W)); zeta=eps/100
    assert all(1<=x<=4 for x in g)
    assert psd(sub(H,sc(s/2,dg(g)))) and psd(sub(sc(4*s,dg(g)),H))
    def cells(H):return [(sq(H[j][i])/(g[i]*g[j]*s*s),i,j)for i in range(m)for j in range(i+1,m)]
    it=0
    while m>1:
        J=2*sum(x for x,_,_ in cells(H))
        if J<=zeta*zeta:break
        v,i,j=max(cells(H)); mval=dyroot(v)
        raw=H[j][i]/z(s); phase=raw/z(dyroot(sq(raw)))
        d0=rr(H[j][j])/g[j]/s-rr(H[i][i])/g[i]/s
        p=(-1 if d0>=0 else 1)*2*mval/(abs(d0)+dyroot(d0*d0+4*v))
        rho=g[j]/g[i]; ww=phase*z(p/((1+dyroot(1+p*p))*dyroot(rho)))
        w=K(roundq(ww.x),roundq(ww.y)); den=1+rho*sq(w)
        R=eye(m); R[i][i]=R[j][j]=z((1-rho*sq(w))/den)
        R[i][j]=-z(2*rho/den)*cj(w);R[j][i]=z(2/den)*w
        assert mul(mul(star(R),dg(g)),R)==dg(g)
        H=mul(mul(star(R),H),R);W=mul(W,R)
        assert mul(mul(star(W),M),W)==sc(groot,dg(g))
        assert sq(H[j][i])/(g[i]*g[j]*s*s)<=v/4
        assert 2*sum(x for x,_,_ in cells(H))<=J-QQ(3,2)*v
        cnt['metric_rotations']+=1;cnt['actual_cell_decrease']+=1;cnt['complex_rotations']+=int(bool(w.y))
        it+=1;assert it<10000
    assert H==sc(1/groot,mul(mul(star(W),A),W))
    return [col(W,i)for i in range(m)]
def bridge(A,M,vs,s,eps):
    n=len(M);m=len(vs);W=cat(vs,n);g=[norm2(v,M)for v in vs];H=mul(mul(star(W),A),W)
    assert mul(mul(star(W),M),W)==dg(g)
    eta=eps/(10**4*n)
    edge=lambda i,j:sq(H[j][i])>=eta*eta*g[i]*g[j]*s*s
    seen=set(); comps=[]; alphas={}
    for o in range(m):
        if o in seen:continue
        seen.add(o); que=[o]; comp=[o]; alphas[o]=z(1)
        while que:
            i=que.pop(0)
            for j in range(m):
                if j in seen or not edge(i,j):continue
                alphas[j]=alphas[i]*H[j][i]/z(s*g[j])
                ratio=sq(alphas[j])*g[j]/(sq(alphas[i])*g[i])
                assert ratio==sq(H[j][i])/(g[i]*g[j]*s*s)
                assert eta**2<=ratio<=16
                cnt['bridge_edges']+=1;seen.add(j);que.append(j);comp.append(j)
        comps.append(comp)
    cnt['graph_components']+=len(comps)
    compid={j:i for i,S in enumerate(comps)for j in S}
    Hp=[[H[i][j]if compid[i]==compid[j]else z()for j in range(m)]for i in range(m)]
    assert psd(sub(H,sc(1-2*n*eta,Hp))) and psd(sub(sc(1+2*n*eta,Hp),H))
    cnt['component_pinching']+=2*m*m
    final=[]
    for comp in comps:
        go=g[comp[0]];raw=[]
        for i in comp:
            v=scale(alphas[i],vs[i]);ratio=norm2(v,M)/go
            assert eta**(2*n)<=ratio<=16**n
            steps=0
            while ratio<1:v=sc(2,v);ratio*=4;steps+=1
            while ratio>4:v=sc(QQ(1,2),v);ratio/=4;steps+=1
            assert norm2(v,M)==go*ratio and 1<=ratio<=4
            cnt['bridge_rescale']+=1;cnt['bridge_dyadic_steps']+=steps;raw.append(v)
        final+=local_jacobi(A,M,raw,s,go,eps)
    return final
def reconstruct(A,M,vs,eps):
    n=len(M);Q=cat(vs,n);g=[norm2(v,M)for v in vs]
    assert len(vs)==n and mul(mul(star(Q),M),Q)==dg(g)
    H=mul(mul(star(Q),A),Q);D=dg([rr(H[i][i])for i in range(n)])
    assert psd(sub(D,sc(1-eps,H))) and psd(sub(sc(1+eps,H),D))
    L=mul(mul(dg([1/x for x in g]),star(Q)),M);assert mul(L,Q)==eye(n)
    B=mul(mul(star(L),D),L)
    assert psd(sub(B,sc(1-eps,A))) and psd(sub(sc(1+eps,A),B))
    cnt['generalized_final_loewner']+=4*n*n
    return Q,g,B
def scalarstep(x,c,P):
    a=(1+x-c)**P;b=(1-x+c)**P;return a/(a+b)
def matrixstep(F,c,P):
    n=len(F);Z=sub(F,sc(c,eye(n)));L=powmat(add(eye(n),Z),P);R=powmat(sub(eye(n),Z),P)
    return mul(L,inv(add(L,R)))
def fullmetric(a,B,U,eps):
    # B is only a known-value fixture isometry; never used to choose pivots.
    n=len(B);M=mul(star(B),B);A0=mul(mul(U,dg(a)),star(U));A=mul(mul(star(B),A0),B)
    T=mul(inv(M),A);T0=mul(mul(B,T),inv(B));assert T0==A0
    for v in [QQ.zero,QQ(1,2),QQ.one,a[0],a[0]+1]:
        assert inertia(sub(A,sc(v,M)))==(sum(x>v for x in a),sum(x<v for x in a),sum(x==v for x in a))
        cnt['metric_inertia']+=1
    W=gs([col(eye(n),i)for i in range(n)],M);g=[norm2(w,M)for w in W];Wmat=cat(W,n)
    # metric block Lanczos original powers with dependent/next seed handling
    orig=[];raw=[]
    for i in range(n):
        v=col(eye(n),i)
        for q in range(n+1):
            w=res(v,orig,M)
            if zero(w):break
            orig.append(v);raw.append(w)
            if len(raw)==n:break
            v=mul(T,v)
        if len(raw)==n:break
    R=cat(raw,n);gg=[norm2(w,M)for w in raw]
    J=mul(mul(mul(dg([1/x for x in gg]),star(R)),M),mul(T,R))
    assert mul(R,J)==mul(T,R)
    assert all(not J[i][j]for i in range(n)for j in range(n)if abs(i-j)>1)
    assert mul(star(J),dg(gg))==mul(dg(gg),J);cnt['metric_lanczos']+=n*n
    r=sum(x>0 for x in a);th=QQ(1,100*n);groups=[];i=0
    # The fixture knows the rational generalized labels. x_i=lambda_i
    # is a permitted scale estimate; all actual chosen cuts checked.
    for j in range(r):
        if j==r-1 or a[j]>=(1+10*th)*a[j+1]:
            s=a[j];groups.append((i,j,s));i=j+1
    t=eps/(10**5*n**3);u=t/(64*n*n*2**n)
    banks=[]
    for i,j,s in groups:
        lo=(1-4*th)*s;hi=(1+5*th)*a[i];cl=lo/(lo+s);ch=hi/(hi+s)
        fs=[v/(v+s)for v in a];assert all(abs(x-c)>=th/10 for x in fs for c in (cl,ch))
        F=mul(T,inv(add(T,sc(s,eye(n)))))
        assert mul(mul(B,F),inv(B))==mul(mul(U,dg(fs)),star(U))
        for c in [cl,ch]:
            X=matrixstep(F,c,4);exact=mul(mul(U,dg([scalarstep(x,c,4)for x in fs])),star(U))
            assert mul(mul(B,X),inv(B))==exact;cnt['literal_filter']+=n*n
        power=4
        while True:
            vals=[x*(1-x)*scalarstep(x,cl,power)*(1-scalarstep(x,ch,power))for x in fs]
            ok=all(QQ(1,8)<=vals[k]<=QQ(1,4)for k in range(i,j+1))
            for p,q,ss in groups:
                if p==i:continue
                rw=min(s/ss,ss/s);ok=ok and all(vals[k]<=2*u*rw for k in range(p,q+1))
            if ok:break
            power*=2;assert power<=2048
        assert all(not vals[k]for k in range(r,n))
        cnt['taper_cells']+=n
        Lg=mul(mul(inv(B),mul(mul(U,dg(vals)),star(U))),B)
        cand=mul(Lg,Wmat);chosen=[];used=[];vs=[]
        for k in range(j-i+1):
            residual=[res(col(cand,h),chosen,M)for h in range(n)]
            scores=[norm2(v,M)/g[h]for h,v in enumerate(residual)]
            h=max((l for l in range(n)if l not in used),key=lambda l:scores[l])
            assert scores[h]>=QQ(1,64*n)
            # actual conceptual norm computed via the known isometry
            assert all(norm2(mul(B,v),eye(n))/g[h0]==scores[h0]for h0,v in enumerate(residual))
            vs.append(residual[h]);chosen.append(col(cand,h));used.append(h);cnt['metric_greedy']+=1
        for p,q,ss in groups:
            if p==i:continue
            rw=min(s/ss,ss/s)
            leak=sum((sq(dot(col(U,k),mul(B,v),eye(n)))/norm2(v,M)for k in range(p,q+1)for v in vs),QQ.zero)
            assert leak<=(t*rw)**2;cnt['weighted_leakage']+=1
        banks+=vs
    raw=gs(banks,M)
    Q=cat(raw,n);gg=[norm2(v,M)for v in raw];assert mul(mul(star(Q),M),Q)==dg(gg)
    cnt['global_orthogonality']+=r*r
    full=[]
    for i,j,s in groups:full+=bridge(A,M,raw[i:j+1],s,eps)
    if r<n:
        P0=mul(mul(inv(B),mul(mul(U,dg([QQ.zero]*r+[QQ.one]*(n-r))),star(U))),B)
        assert zero(mul(T,P0))
        v0=gs([col(P0,j)for j in range(n)],M,True);assert len(v0)==n-r
        full+=v0;cnt['exact_kernels']+=n-r
    return reconstruct(A,M,full,eps)
def spdinvborder(M):
    D=prod(q.denominator for a in M for x in a for q in (x.x,x.y));B=sc(D,M)
    d=QQ.one; S=[]
    for i in range(len(M)):
        p=[[B[j][i]]for j in range(i)]; a=rr(B[i][i])
        if i:
            u=mul(S,p); dp=d*a-rr(mul(star(p),u)[0][0])
            T=sc(1/d,add(sc(dp,S),mul(u,star(u))))
            S=[row+[-u[k][0]]for k,row in enumerate(T)]+[[-cj(x[0])for x in u]+[z(d)]]
        else:
            dp=a;S=[[z(d)]]
        d=dp;assert d>0 and d.denominator==1
        assert all(x.x.denominator==x.y.denominator==1 for row in S for x in row)
        cnt['spd_bordering']+=1
    X=sc(D/d,S);assert mul(M,X)==eye(len(M));return X
# Full weighted physical spectral filtering, positive and null ranks.
# Known exact spectrum only supplies validated group cuts and scalar powers.
for cf in (0,1):
    a=list(map(QQ,[2**8,1,1] if cf else [2**8,1,0]));n=len(a)
    D=dg([QQ(2**30),QQ(1,2**20),QQ(2**8)])
    X=eye(n);X[0][1]=K(QQ(1,3),QQ(1,5)if cf else QQ.zero);X[1][2]=z(QQ(1,7))
    B=mul(D,X);U=basis(n,cf)
    M=mul(star(B),B);assert spdinvborder(M)==inv(M)
    fullmetric(a,B,U,QQ(1,8))
# Direct arbitrary non-square metric bridge with genuinely enormous spread,
# significant edges in two components, and a tiny cross component.
for cf in (0,1):
    n=5;g0=list(map(QQ,[1,3,5,7,11]))
    M0=dg(g0);A0=dg([2*x for x in g0])
    for i,j in [(0,1),(1,2),(3,4)]:
        v=K(QQ(2,5),QQ(1,7)if cf else QQ.zero)
        A0[i][j]=v;A0[j][i]=cj(v)
    if cf:
        A0[0][2]=K(QQ(1,9),QQ(1,4));A0[2][0]=cj(A0[0][2])
    A0[2][3]=z(QQ(1,2**40));A0[3][2]=cj(A0[2][3])
    D=dg([QQ(2**120),QQ(1,2**85),QQ(2**37),QQ(1,2**190),QQ(2**230)])
    M=mul(mul(D,M0),D);A=mul(mul(D,A0),D)
    assert psd(sub(A,sc(QQ(1,2),M))) and psd(sub(sc(4,M),A))
    before=cnt['bridge_edges'];final=bridge(A,M,[col(eye(n),i)for i in range(n)],QQ.one,QQ(1,100))
    assert cnt['bridge_edges']-before==3
    reconstruct(A,M,final,QQ(1,100))
# Literal pair/GSVD with endpoints and common kernel, rational left factors.
for cf in (0,1):
    r=4;n=5;U=basis(r,cf)
    X=eye(r);X[0][1]=z(QQ(1,7));X[2][3]=K(QQ(1,9),QQ(1,5)if cf else QQ.zero)
    B0=mul(dg([QQ(2**30),QQ(1,2**20),QQ(2**15),QQ(1,2**10)]),X)
    R0=mul(star(U),B0)
    ca=list(map(QQ,[0,QQ(3,5),QQ(4,5),1]));sa=list(map(QQ,[1,QQ(4,5),QQ(3,5),0]))
    A0=mul(dg(ca),R0);B1=mul(dg(sa),R0)
    A=[row+[z()]for row in A0]+[[z()for _ in range(n)]for _ in range(2)]
    B=[row+[z()]for row in B1]+[[z()for _ in range(n)]]
    C=mul(star(A),A);D=mul(star(B),B);P=add(C,D);assert not P[-1][-1]
    ph=K(QQ(3,5),QQ(4,5))if cf else z(1)
    V=unitrot(r,1,2,QQ(1,2**30),ph)
    Q0=mul(mul(inv(B0),U),V)
    Q0=mul(Q0,dg([QQ(2**33),QQ(1,2**41),QQ(2**23),QQ(1,2**17)]))
    Q=Q0+[[z()for _ in range(r)]]
    G=mul(mul(star(Q),P),Q);g=[rr(G[i][i])for i in range(r)]
    assert G==dg(g);L=mul(mul(dg([1/x for x in g]),star(Q)),P)
    assert mul(L,Q)==eye(r) and mul(Q,L)==dg([QQ.one]*r+[QQ.zero])
    QI=select(Q,[1,2]);Ci=mul(mul(star(QI),C),QI);Di=mul(mul(star(QI),D),QI);Pi=add(Ci,Di)
    HF=add(Ci,mul(mul(Ci,inv(Di)),Ci))
    assert HF==mul(Pi,mul(inv(Di),Ci)) and HF==star(HF)
    tau=[rr(HF[i][i])/g[i+1]for i in range(2)]
    Hd=dg([g[i+1]*tau[i]for i in range(2)]);small=QQ(1,2**20)
    assert psd(sub(Hd,sc(1-small,HF))) and psd(sub(sc(1+small,HF),Hd))
    cnt['pair_odds']+=8
    cv=[QQ.zero]+[t/(1+t)for t in tau]+[QQ.one];dv=[1-t for t in cv]
    Chat=mul(mul(star(L),dg([g[i]*cv[i]for i in range(r)])),L)
    Dhat=mul(mul(star(L),dg([g[i]*dv[i]for i in range(r)])),L)
    assert add(Chat,Dhat)==P;cnt['pair_exact_sum']+=n*n
    eps=QQ(1,100)
    for X0,Xh in [(C,Chat),(D,Dhat)]:
        assert psd(sub(Xh,sc(1-eps,X0))) and psd(sub(sc(1+eps,X0),Xh));cnt['pair_loewner']+=2*n*n
    assert zero(mul(C,col(Q,0))) and zero(mul(D,col(Q,3)));cnt['exact_kernels']+=2
    for t in [QQ(1,2**50),QQ(1,2),QQ.one,QQ(2**50)]:
        K0=add(C,sc(t,D));Kh=add(Chat,sc(t,Dhat))
        Ki=mul(mul(Q,dg([1/(g[i]*(cv[i]+t*dv[i]))for i in range(r)])),star(Q))
        assert mul(Kh,Ki)==mul(Ki,Kh)==dg([QQ.one]*r+[QQ.zero])
        Kinv=inv([row[:r]for row in K0[:r]]) 
        Kinv=[row+[z()]for row in Kinv]+[[z()for _ in range(n)]]
        assert psd(sub(Ki,sc(1/(1+eps),Kinv))) and psd(sub(sc(1/(1-eps),Kinv),Ki))
        cnt['all_shift_inverse']+=2*n*n
    hs=[];ks=[]
    for F0,label,NN in [(A,cv,len(A)),(B,dv,len(B))]:
        orig=mul(F0,Q);ids=sorted([i for i in range(r)if label[i]],key=lambda i:label[i],reverse=True)
        vv=gs([col(orig,i)for i in ids],eye(NN));cols=[[[z()]for _ in range(NN)]for _ in range(r)]
        for idx,v in zip(ids,vv):cols[idx]=v
        W=cat(cols,NN);norms=[norm2(v,eye(NN))for v in cols]
        assert mul(star(W),W)==dg(norms);cnt['physical_factor_orth']+=r*r
        Hhat=mul(W,L);E=sub(F0,Hhat)
        assert psd(sub(sc(eps*eps,mul(star(F0),F0)),mul(star(E),E)))
        cnt['right_actions']+=n*n
        Er=sub(orig,W);Gi=dg([1/x for x in g])
        assert psd(sub(sc(eps*eps,mul(mul(orig,Gi),star(orig))),mul(mul(Er,Gi),star(Er))))
        cnt['whitened_adjoint_actions']+=NN*NN
        if F0 is A:hs=norms
        else:ks=norms
    for h,k in zip(hs,ks):
        assert h+k>0 and h/(h+k)+k/(h+k)==1
        cnt['actual_cs']+=1
# Exact example family for the qualitative signed barrier:
# rational-power ratios of directions, with exact M-orthogonality.
for k in [-4,-2,0,1,2,4]:
    x=QQ(2**100);y=x**k;M=dg([x,QQ.one]);H=[[z(),z(1)],[z(1),z()]]
    Q=[[z(1),z(y)],[z(y),z(-x)]]
    G=mul(mul(star(Q),M),Q);assert not G[0][1]
    g=[rr(G[i][i])for i in range(2)];L=mul(mul(dg([1/a for a in g]),star(Q)),M)
    diag=mul(mul(star(Q),H),Q)
    B=mul(mul(star(L),dg([rr(diag[i][i])for i in range(2)])),L)
    E=sub(H,B); # relative action squared in normalized metric
    E2=mul(mul(E,inv(M)),E);H2=mul(mul(H,inv(M)),H)
    assert inertia(sub(sc(QQ(1,9),H2),E2))[1]>0
    cnt['signed_barrier_cells']+=1
assert cnt['complex_rotations']>0
print(json.dumps({'status':'PASS','counts':cnt},sort_keys=True,indent=2))
