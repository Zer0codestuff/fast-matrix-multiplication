from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import json, random

rng=random.Random(741813)
S=Counter()
BITS=144
DEN=1<<BITS
EPS=F(1,10)

def Z(n,m):return [[F(0) for _ in range(m)] for _ in range(n)]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A):return [list(x) for x in zip(*A)] if A else []
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(A,s):return [[x*s for x in a] for a in A]
def mm(A,B):
    S['matrix_products']+=1
    BT=tr(B)
    return [[sum((x*y for x,y in zip(a,b)),F(0)) for b in BT] for a in A]
def crop(A,r,c):return [[A[i][j] for j in c] for i in r]
def cols(A,c):return crop(A,range(len(A)),c)
def maxabs(A):return max((abs(x) for a in A for x in a),default=F(0))
def inf(A):return max((sum(map(abs,a),F(0)) for a in A),default=F(0))
def fro2(A):return sum((x*x for a in A for x in a),F(0))
def trace(A):return sum((A[i][i] for i in range(len(A))),F(0))
def rd(x):return F(round(x*DEN),DEN)
def rnd(A):return [[rd(x) for x in a] for a in A]
def sym(A):return sc(add(A,tr(A)),F(1,2))
def symrd(A):return rnd(sym(A))

def inv(A):
    n=len(A)
    if n==0:return []
    B=[list(row)+v for row,v in zip(A,I(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if B[j][i])
        B[i],B[p]=B[p],B[i]
        v=B[i][i];B[i]=[x/v for x in B[i]]
        for j in range(n):
            if i==j:continue
            v=B[j][i]
            if v:B[j]=[x-v*y for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]

def det(A):
    n=len(A);B=[list(row) for row in A];out=F(1)
    for i in range(n):
        pp=[j for j in range(i,n) if B[j][i]]
        if not pp:return F(0)
        p=pp[0]
        if p!=i:B[i],B[p]=B[p],B[i];out=-out
        v=B[i][i];out*=v
        for j in range(i+1,n):
            w=B[j][i]/v
            for k in range(i+1,n):B[j][k]-=w*B[i][k]
    return out

def project(V):return mm(mm(V,inv(mm(tr(V),V))),tr(V))
def diag(d):return [[F(x if i==j else 0) for j in range(len(d))] for i,x in enumerate(d)]

def sprefix(P,bits):
    l=len(bits)
    M=crop(P,range(l),range(l))
    for i,b in enumerate(bits):M[i][i]-=1-b
    return M

def direct(P,bits,r):
    n=len(P);a=sum(bits);b=len(bits)-a
    if bits:
        M=sprefix(P,bits);p=(-1)**b*det(M)
        if p==0:return None
        assert p>0
        C=inv(M)
        ii=[i for i,x in enumerate(bits) if x];ee=[i for i,x in enumerate(bits) if not x]
        aa=sum((C[i][i] for i in ii),F(0));bb=sum((C[i][i] for i in ee),F(0));h=sum((C[i][j]**2 for i in ii for j in ee),F(0))
    else: p=F(1);aa=bb=h=F(0);C=[]
    return p,(aa,bb,h),score(n,r,a,b,(aa,bb,h)),C

def score(n,r,a,b,logs):
    aa,bb,h=logs;u=aa-a;v=-bb-b
    return ((r-a)*(n-r-b)+(r-a+1)*u+(n-r-b+1)*v+u*v+h)/(r*(n-r))

def p_q(P,r):
    n=len(P);p={tuple(j):det(crop(P,j,j)) for j in combinations(range(n),r)}
    assert sum(p.values())==1 and min(p.values())>=0
    q={J:F(0) for J in p}
    for J,w in p.items():
        for i in J:
            for k in set(range(n))-set(J):
                JJ=tuple(sorted(set(J)-{i}|{k}));q[JJ]+=w/(r*(n-r))
    assert sum(q.values())==1
    for J,w in p.items():
        if w:
            assert q[J]/w==(trace(inv(crop(P,J,J)))-r)/(r*(n-r));S['exact_full_swap_identities']+=1
    return p,q

def enum_prefix(p,q,bits):
    good=lambda J:all((i in J)==b for i,b in enumerate(bits))
    return sum((w for J,w in p.items() if good(J)),F(0)),sum((w for J,w in q.items() if good(J)),F(0))

def exact_prefix_controls(P,r,p,q):
    n=len(P)
    for l in range(n+1):
        for bits in product([0,1],repeat=l):
            pp,qq=enum_prefix(p,q,bits);D=direct(P,bits,r)
            if not pp:
                assert D is None;S['zero_mass_prefixes']+=1;continue
            assert D[0]==pp and D[2]==qq/pp;S['exact_prefix_scores']+=1

# Ordinary fixed-grid Hermitian inverse using SPD Gram and actual Newton steps.
# Small fixture guards are stronger than the theorem's polynomial asymptotic ones.
def invgrid(H):
    n=len(H);G=symrd(mm(H,tr(H)))
    scale=F(1)
    while scale<inf(G):scale*=2
    B=rnd(sc(G,1/scale));X=I(n);target=F(1,1<<78)
    for it in range(400):
        err=inf(sub(I(n),rnd(mm(B,X))))
        if err<=target:break
        X=symrd(sub(sc(X,2),rnd(mm(rnd(mm(X,B)),X))))
        S['actual_newton_steps']+=1
    else:raise AssertionError(('Newton cap',n,float(err)))
    C=rnd(sc(mm(X,tr(H)),1/scale))
    resid=inf(sub(I(n),rnd(mm(H,C))))
    assert resid<F(1,1<<45),('inverse residual',n,float(resid))
    S['actual_guarded_inverses']+=1
    return symrd(C)

# Arithmetic in R[u,v]/(u^2,v^2), coefficient order 0,u,v,uv.
def jcrop(A,r,c):return [crop(M,r,c) for M in A]
def jadd(A,B):return [add(M,N) for M,N in zip(A,B)]
def jsub(A,B):return [sub(M,N) for M,N in zip(A,B)]
def jmm(A,B,rounded):
    out=[Z(len(A[0]),len(B[0][0])) for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i&j:continue
            out[i|j]=add(out[i|j],mm(A[i],B[j]))
    S['four_coefficient_products']+=1
    return [rnd(M) for M in out] if rounded else out

def jinv(W,rounded):
    C=invgrid(W[0]) if rounded else inv(W[0]);f=lambda A:rnd(A) if rounded else A
    U,V,Z1=W[1:]
    CU=f(mm(C,U));CV=f(mm(C,V))
    CUC=f(mm(CU,C));CVC=f(mm(CV,C));CZC=f(mm(f(mm(C,Z1)),C))
    cross=f(sub(add(f(mm(CUC,f(mm(V,C)))),f(mm(CVC,f(mm(U,C))))),CZC))
    T=[C,sc(CUC,-1),sc(CVC,-1),cross]
    J=jmm(W,T,rounded)
    err=max(maxabs(sub(J[0],I(len(C)))),*(maxabs(x) for x in J[1:]))
    assert err<(F(1,1<<35) if rounded else F(1,1<<120)),('jet inverse',float(err))
    S['jet_inverse_checks']+=1
    return T

def choose(P,r,rounded,enumerate_law=None):
    n=len(P);h=EPS/(1000*n);bits=[];logs=(F(0),F(0),F(0));prev=F(1);modes=Counter()
    root=[P,Z(n,n),Z(n,n),Z(n,n)]
    if rounded:
        # actual perturbed symmetric fixed-grid reference, not exact P passed to the algorithm
        Q=rnd(P)
        for i in range(n):
            for j in range(i,n):
                t=F(rng.randrange(-3,4),1<<100);Q[i][j]+=t
                if i!=j:Q[j][i]+=t
        root[0]=Q
    def rec(K,L):
        nonlocal bits,logs,prev
        m=len(L)
        if m==1:
            i=L[0];assert i==len(bits)
            assert max(maxabs(sub(K[k],tr(K[k]))) for k in range(4))<(F(1,1<<45) if rounded else F(1,1<<120))
            base=K[0][0][0]
            if base<=2*h: choices=[0];modes['forced_exclude']+=1
            elif base>=1-2*h:choices=[1];modes['forced_include']+=1
            else:choices=[0,1];modes['interior']+=1
            old=direct(P,bits,r);assert old and old[2]==prev
            trials=[]
            for v in choices:
                h0=base-(1-v);assert abs(h0)>=h/2
                pu=K[1][0][0]+v;pv=K[2][0][0]+1-v;puv=K[3][0][0]
                inc=(pu/h0,pv/h0,pu*pv/h0**2-puv/h0)
                log2=tuple(x+y for x,y in zip(logs,inc))
                if rounded:log2=tuple(rd(x) for x in log2)
                a=sum(bits)+v;b=len(bits)+1-a
                val=score(n,r,a,b,log2)
                DD=direct(P,bits+[v],r);assert DD
                assert DD[0]/old[0]>=h/2
                dif=max(abs(x-y) for x,y in zip(log2,DD[1]))
                assert dif<(F(1,1<<33) if rounded else F(1,1<<120)),('jet derivative',float(dif),n)
                assert abs(val-DD[2])<(F(1,1<<32) if rounded else F(1,1<<120))
                S['candidate_jet_scores']+=1
                trials.append((val,v,log2,DD))
            _,v,logs,DD=min(trials,key=lambda t:(t[0],t[1]))
            bits.append(v);prev=DD[2]
            assert prev<=1+EPS
            assert fro2(DD[3])<=len(bits)*(3*n*n)**2
            if enumerate_law:
                pp,qq=enum_prefix(*enumerate_law,bits);assert pp==DD[0] and qq/pp==DD[2]
            S['chosen_prefix_guards']+=1
            return
        k=m//2;left=list(range(k));right=list(range(k,m));start=len(bits)
        rec(jcrop(K,left,left),L[:k]);bb=bits[start:start+k];assert len(bb)==k
        W=jcrop(K,left,left)
        for j,v in enumerate(bb):
            W[0][j][j]-=1-v;W[1][j][j]+=v;W[2][j][j]+=1-v
        C=jinv(W,rounded)
        new=jsub(jcrop(K,right,right),jmm(jmm(jcrop(K,right,left),C,rounded),jcrop(K,left,right),rounded))
        if rounded:new=[symrd(A) for A in new]
        rec(new,L[k:]);S['recursive_schur_nodes']+=1
    rec(root,list(range(n)))
    J=[i for i,b in enumerate(bits) if b];assert len(J)==r
    cut=trace(inv(crop(P,J,J)))
    assert cut<=r+(1+EPS)*r*(n-r)
    S['fixed_grid_results' if rounded else 'exact_recursive_results']+=1
    S.update(modes)
    return J

def psd(A):
    n=len(A);B=[list(a) for a in A]
    for i in range(n):
        v=B[i][i]
        if v<0:return False
        if v==0:
            if any(B[i][j] for j in range(i+1,n)):return False
            continue
        for j in range(i+1,n):
            for k in range(i+1,n):B[j][k]-=B[j][i]*B[i][k]/v
    return True

def reveal_control(n,r):
    V=I(n)
    for _ in range(3):
        x=[[F(rng.randrange(-3,4))] for _ in range(n)]
        if not fro2(x):continue
        H=sub(I(n),sc(mm(x,tr(x)),2/fro2(x)));V=mm(V,H)
    P=mm(cols(V,range(r)),tr(cols(V,range(r))))
    J=choose(P,r,True);K=[i for i in range(n) if i not in J]
    ss=[F(1,2**i) for i in range(n)];A=mm(diag(ss),tr(V));C=cols(A,J);D=cols(A,K)
    X=crop(tr(V),range(r),range(n));Fmat=mm(inv(cols(X,J)),cols(X,K))
    R=sub(D,mm(C,Fmat));assert all(not x for row in R[:r] for x in row)
    # Full algebraic rank certificate and conservative min singular lower, no floating eigensolver.
    G=mm(tr(C),C);assert psd(sub(G,sc(I(r),ss[r-1]**2/F(3*n*n))))
    Cp=mm(inv(G),tr(C));E=sub(D,mm(C,mm(Cp,D)))
    assert fro2(Fmat)<=3*n*n;assert fro2(E)<=fro2(R)
    assert fro2(mm(Cp,D))<=(8*n*n)**2
    S['known_spectrum_rank_reveal']+=1


def house(n):
    V=I(n)
    for _ in range(2):
        x=[[F(rng.randrange(-3,4))] for _ in range(n)]
        if fro2(x):V=mm(V,sub(I(n),sc(mm(x,tr(x)),2/fro2(x))))
    return V

def allsets(n):return [J for k in range(n+1) for J in combinations(range(n),k)]
def ceilq(x):return -((-x.numerator)//x.denominator)
def pow2(k):return F(1<<k) if k>=0 else F(1,1<<(-k))
def floorpow2(x):
    assert x>0;k=x.numerator.bit_length()-x.denominator.bit_length()
    while pow2(k)>x:k-=1
    while pow2(k+1)<=x:k+=1
    return k

def compact(x):
    assert x>0;k=floorpow2(x);step=pow2(k-100);y=round(x/step)*step
    assert y>0 and abs(y/x-1)<=F(1,1<<99);S['compact_ratio_roundings']+=1
    return y

def problem(A,W,r,lam,delta):
    n=len(A[0]);m=len(A);G0=mm(tr(A),A);G=add(G0,sc(I(n),delta));C=inv(add(G,sc(I(n),lam)));K=mm(G,C);K2=mm(G,inv(add(G,sc(I(n),lam/2))));Y=mm(A,W);BY=mm(tr(A),Y)
    Q=mm(C,BY);H1=sc(mm(Q,tr(Q)),-1)
    # exact M top inverse Schur identity; B^*Y used to compute actual target residual
    top=inv(add(sc(I(m),lam),sc(mm(A,tr(A)),lam/(lam+delta))))
    mu=lam*trace(mm(mm(tr(Y),top),Y));assert mu/lam<=2*r
    return G,Y,BY,K,H1,K2,mu

def resloss(P,J):
    G,Y,BY,*_=P
    if not J:return fro2(Y)
    C=inv(crop(G,J,J));Z0=crop(BY,J,range(len(BY[0])))
    ans=fro2(Y)-trace(mm(mm(tr(Z0),C),Z0));assert ans>=0
    return ans

def exact_laws(P,lam,r):
    G,Y,BY,K,H1,K2,mu=P;n=len(G);z0=det(add(I(n),sc(G,1/lam)));z2=det(add(I(n),sc(G,2/lam)))
    p={};q={};g={}
    for J in allsets(n):
        dd=det(crop(G,J,J));p[J]=dd/lam**len(J)/z0;q[J]=dd*(2/lam)**len(J)/z2;g[J]=resloss(P,J)
        assert p[J]>0 and q[J]>0
        # First derivative of sum over all virtual labels: exactly the sum of singleton virtual determinant increments.
        rr=len(J);B0=crop(G,J,J);proj=F(0)
        for h in range(r):
            c=crop(BY,J,[h]);aug=[list(row)+[c[i][0]] for i,row in enumerate(B0)]+[[x[0] for x in c]+[sum(Y[i][h]**2 for i in range(len(Y)))]]
            proj+=det(aug)/dd;S['virtual_singleton_gram_coefficients']+=1
        assert proj==g[J]
        assert q[J]/p[J]==F(2)**len(J)/(z2/z0)
    assert sum(p.values())==sum(q.values())==1
    assert sum(p[J]*g[J] for J in p)==mu
    assert sum(p[J]*len(J) for J in p)==trace(K)
    S['literal_target_tilt_laws']+=len(p)
    return p,q,g

def dstate(P,bits,lam,r,law):
    G,Y,BY,K,H1,K2,mu=P;l=len(bits);n=len(K)
    if bits:
        M=crop(K,range(l),range(l));N2=crop(K2,range(l),range(l))
        for i,b in enumerate(bits):M[i][i]-=1-b;N2[i][i]-=1-b
        p=(-1)**(l-sum(bits))*det(M);q=(-1)**(l-sum(bits))*det(N2);assert p>0 and q>0
        D=trace(mm(inv(M),crop(H1,range(l),range(l))))
    else:p=q=F(1);D=F(0)
    if law:
        pp,qq,gg=law;good=lambda J:all((i in J)==b for i,b in enumerate(bits))
        assert sum(v for J,v in pp.items() if good(J))==p
        assert sum(v for J,v in qq.items() if good(J))==q
        risk=sum(v*gg[J] for J,v in pp.items() if good(J))/p
        assert D==(risk-mu)/lam
        S['literal_prefix_derivatives']+=1
    return p,q,D

def choose_target(A,W,r,lam,delta,rounded,enumerate_law,kcut_override=None):
    n=len(A[0]);P=problem(A,W,r,lam,delta);G,Y,BY,K,H1,K2,mu=P;law=exact_laws(P,lam,r) if enumerate_law else None
    # Use exact known trace upper rather than generous production bound, still valid theorem parameters.
    k0=ceilq(trace(K));kcut=2*k0+12 if kcut_override is None else kcut_override
    assert kcut>=2*k0+3
    w=pow2(1+2*k0-kcut)
    bits=[];log=F(0);odds=w;prev=1+w
    if kcut<=n:
        full=dstate(P,[1]*n,lam,r,law);assert w*full[1]/full[0]>=2;S['active_exponential_cardinality_caps']+=1
    def clean(J):return [J[0],J[1],Z(len(J[0]),len(J[0][0])),Z(len(J[0]),len(J[0][0]))]
    def jm(A,B):return clean(jmm(A,B,rounded))
    def js(A,B):return clean(jsub(A,B))
    def ji(A):return clean(jinv(A,rounded))
    A0=[K,H1,Z(n,n),Z(n,n)];A2=K2
    if rounded:
        A0=[symrd(T) for T in A0];A2=symrd(A2)
        for A1 in (A0[0],A0[1],A2):
            for i in range(n):
                for j in range(i,n):
                    e=F(rng.randrange(-2,3),1<<110);A1[i][j]+=e
                    if i!=j:A1[j][i]+=e
    def rec(Kj,Kq,L):
        nonlocal bits,log,odds,prev
        m=len(L)
        if m==1:
            p0=Kj[0][0][0];q0=Kq[0][0];d=Kj[1][0][0];old=dstate(P,bits,lam,r,law);assert prev==1+old[2]/(2*r)+w*old[1]/old[0]
            trials=[]
            for b in (0,1):
                pi=p0 if b else 1-p0;qi=q0 if b else 1-q0;assert pi>0 and qi>0
                dnew=log+d/(p0-(1-b));one=odds*qi/pi
                if rounded:dnew=rd(dnew);one=compact(one)
                candidate=dstate(P,bits+[b],lam,r,law);exact_odds=w*candidate[1]/candidate[0];exact_target=1+candidate[2]/(2*r)
                assert abs(dnew-candidate[2])<(F(1,1<<26) if rounded else F(1,1<<120)),('target jet',n,float(abs(dnew-candidate[2])))
                assert abs(one/exact_odds-1)<(F(1,1<<25) if rounded else F(1,1<<120))
                val=1+dnew/(2*r)+min(one,4);assert abs(val-(exact_target+min(exact_odds,4)))<(F(1,1<<23) if rounded else F(1,1<<120))
                trials.append((val,b,dnew,one,candidate));S['actual_target_prefix_candidates']+=1
            _,b,log,odds,D=min(trials,key=lambda t:(t[0],t[1]));bits.append(b);prev=1+D[2]/(2*r)+w*D[1]/D[0]
            assert prev < 1+w+F(1,50);S['chosen_target_prefixes']+=1
            return
        k=m//2;left=list(range(k));right=list(range(k,m));start=len(bits)
        rec(jcrop(Kj,left,left),crop(Kq,left,left),L[:k]);bb=bits[start:start+k];Wj=jcrop(Kj,left,left);Wq=crop(Kq,left,left)
        for i,b in enumerate(bb):Wj[0][i][i]-=1-b;Wq[i][i]-=1-b
        Cj=ji(Wj);Cq=invgrid(Wq) if rounded else inv(Wq)
        Dj=js(jcrop(Kj,right,right),jm(jm(jcrop(Kj,right,left),Cj),jcrop(Kj,left,right)))
        Dq=sub(crop(Kq,right,right),mm(mm(crop(Kq,right,left),Cq),crop(Kq,left,right)))
        if rounded:Dj=[symrd(T) for T in Dj];Dq=symrd(Dq)
        rec(Dj,Dq,L[k:]);S['recursive_target_schur_nodes']+=1
    rec(A0,A2,list(range(n)));J=[i for i,b in enumerate(bits) if b];assert len(J)<kcut
    # override tighter root potential not used for production but same proof threshold; <=1+w+.02.
    assert resloss(P,J)< (2*(1+w+F(1,50)))*lam*r
    S['rounded_selector_results' if rounded else 'exact_selector_results']+=1
    return J

def ridge(A,J,delta):
    C=cols(A,J);m=len(A)
    if not J:return Z(m,m),C,[]
    G=add(mm(tr(C),C),sc(I(len(J)),delta));X=mm(inv(G),tr(C));H=mm(C,X);return H,C,X

def cur_fixture(m,n,r,trial):
    U=house(m);V=house(n);p=min(m,n);D=Z(m,n)
    for i in range(p):D[i][i]=F(1,2**i) if trial==0 else (F(1,2**i) if i<r else F(0))
    A=mm(mm(U,D),tr(V));Dr=[[D[i][j] if i<r and j<r else F(0) for j in range(n)] for i in range(m)];Ar=mm(mm(U,Dr),tr(V));E=fro2(sub(A,Ar));WR=cols(V,range(r));WL=cols(U,range(r))
    # Guard floor prevents zero tail; choose small dyadic lambda and square delta as in theorem.
    T=E+F(1,1000);lam=pow2(floorpow2(T/(80*r)));dc=pow2(2*(floorpow2(lam*r/(16*n))//2));dr=pow2(2*(floorpow2(lam*r/(16*m))//2))
    assert lam*r/(64*n)<=dc<=lam*r/(16*n) and lam*r/(64*m)<=dr<=lam*r/(16*m)
    J=choose_target(A,WR,r,lam,dc,True,n<=5);I0=choose_target(tr(A),WL,r,lam,dr,True,m<=5)
    HC,C,XC=ridge(A,J,dc);HR,RT,XR=ridge(tr(A),I0,dr)
    eL=fro2(mm(sub(I(m),HC),Ar));eR=fro2(mm(Ar,sub(I(n),HR)));assert eL<=3*lam*r and eR<=3*lam*r
    approx=mm(mm(HC,Ar),HR);loss=fro2(sub(A,approx));assert loss<=E+3*(eL+eR)
    if J and I0:
        # Actual low-rank factorized core with rounded dyadic coordinate factors.
        F1=rnd(mm(XC,WL));F2=rnd(mm(XR,WR));Sig=crop(D,range(r),range(r))
        Chat=mm(mm(mm(C,F1),Sig),mm(tr(F2),tr(RT)));assert fro2(sub(Chat,approx))<F(1,1<<100)
        assert fro2(sub(A,Chat))<=E+18*lam*r+F(1,1<<40)
        S['actual_factorized_core_reconstructions']+=1
    S['two_sided_relative_error_inequalities']+=1

for m,n in [(3,3),(4,3),(3,4),(5,5),(6,4),(4,6),(7,7)]:
    for r in range(1,min(3,min(m,n))+1):
        for trial in (0,1):cur_fixture(m,n,r,trial)
# Exact scalar/recursive trials with moderate lambda and a real cardinality cap on a larger diagonal instance.
for n in (3,4,5):
    A=diag([F(1,2**i) for i in range(n)]);W=cols(I(n),range(1));choose_target(A,W,1,F(1,8),F(1,1024),False,True)
n=18;A=diag([F(1)]+[F(0)]*(n-1));W=cols(I(n),[0]);choose_target(A,W,1,F(1,16),F(1,1024),True,False,kcut_override=10)
assert S['active_exponential_cardinality_caps'] and S['actual_factorized_core_reconstructions'] and S['actual_newton_steps']
print(json.dumps(dict(sorted(S.items())),sort_keys=True,indent=2))
