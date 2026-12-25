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


def house(n,r):
    V=I(n)
    for _ in range(2):
        x=[[F(rng.randrange(-3,4))] for _ in range(n)]
        if fro2(x):V=mm(V,sub(I(n),sc(mm(x,tr(x)),2/fro2(x))))
    return cols(V,range(r))

def allsets(n):return [J for k in range(n+1) for J in combinations(range(n),k)]

def overlaw(V,r,k):
    n=len(V);q=F(k-r,2*(n-r));p={};a={};P=mm(V,tr(V));sets=allsets(n)
    Hrank={J:det(crop(P,J,J)) for J in combinations(range(n),r)}
    Hdrop={J:det(crop(P,J,J))/r for J in combinations(range(n),r-1)}
    assert sum(Hrank.values())==sum(Hdrop.values())==1
    for J in sets:
        h=len(J);VV=crop(V,J,range(r));G=mm(tr(VV),VV) if h else Z(r,r)
        dp=det(G);cof=sum(det(crop(G,[i for i in range(r) if i!=j],[i for i in range(r) if i!=j])) for j in range(r))
        p[J]=q**(h-r)*(1-q)**(n-h)*dp if h>=r else F(0)
        a[J]=q**(h-r+1)*(1-q)**(n-h)*cof/r if h>=r-1 else F(0)
        literal_p=sum((w*q**(h-r)*(1-q)**(n-h) for H,w in Hrank.items() if set(H)<=set(J)),F(0)) if h>=r else F(0)
        literal_a=sum((w*q**(h-r+1)*(1-q)**(n-h) for H,w in Hdrop.items() if set(H)<=set(J)),F(0)) if h>=r-1 else F(0)
        assert p[J]==literal_p and a[J]==literal_a
        if p[J]:assert a[J]/p[J]==q/r*trace(inv(G))
        S['literal_augmentation_drop_laws']+=1
    assert sum(p.values())==sum(a.values())==1
    return p,a,q,P

def over_score(n,r,k,q,logs):
    ls,lq=logs[:2];h=k-r;m=n-r
    return 1+ls/r+F(4,h)*(q*m+q*(1-q)*lq)

def odirect(V,r,k,bits,law):
    p,a,q,P=law;n=len(P);l=len(bits)
    good=lambda J:all((i in J)==b for i,b in enumerate(bits))
    pp=sum((w for J,w in p.items() if good(J)),F(0));aa=sum((w for J,w in a.items() if good(J)),F(0));extra=sum((w*(len(J)-r) for J,w in p.items() if good(J)),F(0))
    if not pp:return None
    if not bits: logs=(F(0),F(0),F(0));C=[]
    else:
        PP=crop(P,range(l),range(l));M=add(sc(I(l),q),sc(PP,1-q))
        for i,b in enumerate(bits):M[i][i]-=1-b
        assert (-1)**(l-sum(bits))*det(M)==pp
        C=inv(M);logs=(trace(mm(C,sc(PP,-(1-q)))),trace(mm(C,sub(I(l),PP))),F(0))
    val=over_score(n,r,k,q,logs)
    assert val==aa/pp+F(4,k-r)*extra/pp
    S['oversampled_prefix_likelihoods']+=1
    return pp,logs,val,C

def thin(V,r,k,rounded):
    n=len(V);over=k>r;P=mm(V,tr(V));law=overlaw(V,r,k) if over else None
    q=law[2] if over else F(0);h=(F(1,1000*n) if over else EPS/(1000*n))
    def lookup(bits):return odirect(V,r,k,bits,law) if over else direct(P,bits,r)
    def value(bits,logs):return over_score(n,r,k,q,logs) if over else score(n,r,sum(bits),len(bits)-sum(bits),logs)
    def clean(J):
        if over:J=[J[0],J[1],J[2],Z(len(J[0]),len(J[0][0]))]
        return J
    def jm(A,B):return clean(jmm(A,B,rounded))
    def ji(A):return clean(jinv(A,rounded))
    def js(A,B):return clean(jsub(A,B))
    def lift(A):return [A,Z(len(A),len(A[0])),Z(len(A),len(A[0])),Z(len(A),len(A[0]))]
    VH=rnd(V) if rounded else V
    if rounded:
        for row in VH:
            for i in range(len(row)):row[i]+=F(rng.randrange(-2,3),1<<100)
    d=(q,F(0),F(1),F(0)) if over else (F(0),)*4
    G=[sc(I(r),1-q),sc(I(r),-(1-q)),sc(I(r),-1),Z(r,r)] if over else [I(r),Z(r,r),Z(r,r),Z(r,r)]
    bits=[];logs=(F(0),F(0),F(0));prev=F(3 if over else 1)
    def rec(K,L):
        nonlocal bits,logs,prev
        m=len(L)
        if m==1:
            base=K[0][0][0]
            if base<=2*h: choices=[0]
            elif base>=1-2*h:choices=[1]
            else:choices=[0,1]
            trials=[];old=lookup(bits);assert old[2]==prev
            for v in choices:
                p0=base-(1-v);assert abs(p0)>=h/2
                pu=K[1][0][0]+(0 if over else v);pv=K[2][0][0]+(0 if over else 1-v);p3=K[3][0][0]
                inc=(pu/p0,pv/p0,F(0) if over else pu*pv/p0**2-p3/p0)
                log2=tuple(x+y for x,y in zip(logs,inc))
                if rounded:log2=tuple(rd(x) for x in log2)
                val=value(bits+[v],log2);D=lookup(bits+[v]);assert D and D[0]/old[0]>=h/2
                assert max(abs(x-y) for x,y in zip(log2,D[1]))<(F(1,1<<27) if rounded else F(1,1<<120)),('thin jets',n,r,k)
                assert abs(val-D[2])<(F(1,1<<27) if rounded else F(1,1<<120))
                trials.append((val,v,log2,D));S['thin_candidate_scores']+=1
            _,v,logs,D=min(trials,key=lambda t:(t[0],t[1]));bits.append(v);prev=D[2]
            assert prev < F(7,2) if over else prev<=1+EPS
            assert fro2(D[3])<=len(bits)*(20*n*n)**2
            return
        k0=m//2;left=list(range(k0));right=list(range(k0,m));start=len(bits)
        rec(jcrop(K,left,left),L[:k0]);bs=bits[start:start+k0]
        W=jcrop(K,left,left)
        for j,v in enumerate(bs):
            W[0][j][j]-=1-v
            if not over:W[1][j][j]+=v;W[2][j][j]+=1-v
        C=ji(W);new=js(jcrop(K,right,right),jm(jm(jcrop(K,right,left),C),jcrop(K,left,right)))
        if rounded:new=[symrd(A) for A in new]
        rec(new,L[k0:]);S['thin_local_recursive_nodes']+=1
    for start in range(0,n,r):
        B=list(range(start,min(n,start+r)));VV=crop(VH,B,range(r));basis=lift(VV);basisT=lift(tr(VV));K=jm(jm(basis,G),basisT)
        for j in range(4):K[j]=add(K[j],sc(I(len(B)),d[j]));K[j]=symrd(K[j]) if rounded else K[j]
        rec(K,B)
        W=[[list(row) for row in A] for A in K]
        for j,v in enumerate(bits[start:start+len(B)]):
            W[0][j][j]-=1-v
            if not over:W[1][j][j]+=v;W[2][j][j]+=1-v
        C=ji(W);GBT=jm(G,basisT);BG=jm(basis,G);G=js(G,jm(jm(GBT,C),BG))
        if rounded:G=[symrd(A) for A in G]
        # Direct core identity on all prior physical flags, used only in verifier.
        ids=list(range(len(bits)));V0=crop(V,ids,range(r));VG=lift(V0);VGT=lift(tr(V0));G0=[sc(I(r),1-q),sc(I(r),-(1-q)),sc(I(r),-1),Z(r,r)] if over else [I(r),Z(r,r),Z(r,r),Z(r,r)]
        W0=clean(jmm(jmm(VG,G0,False),VGT,False))
        for j in range(4):W0[j]=add(W0[j],sc(I(len(ids)),d[j]))
        for i,v in enumerate(bits):
            W0[0][i][i]-=1-v
            if not over:W0[1][i][i]+=v;W0[2][i][i]+=1-v
        C0=clean(jinv(W0,False));Gref=clean(jsub(G0,jmm(jmm(jmm(G0,VGT,False),C0,False),jmm(VG,G0,False),False)))
        assert max(maxabs(sub(A,B)) for A,B in zip(G,Gref))<(F(1,1<<25) if rounded else F(1,1<<120)),('core error',n,r,k)
        S['thin_block_core_checks']+=1
    J=[i for i,v in enumerate(bits) if v]
    if over:
        assert r<=len(J)<=k
        pre=trace(inv(mm(tr(crop(V,J,range(r))),crop(V,J,range(r)))))
        assert pre<8*F(r*(n-r),k-r)
        J+=list(set(range(n))-set(J))[:k-len(J)]
        S['oversampled_actual_results' if rounded else 'oversampled_exact_results']+=1
    else:assert len(J)==r;S['thin_actual_exact_r' if rounded else 'thin_ideal_exact_r']+=1
    assert len(set(J))==k
    sel=crop(V,J,range(r));traceval=trace(inv(mm(tr(sel),sel)))
    assert traceval <= (16*F(r*(n-r+1),k-r+1) if over else r+(1+EPS)*r*(n-r))

for n in range(3,8):
    for r in range(1,n):
        V=house(n,r);assert mm(tr(V),V)==I(r)
        thin(V,r,r,False);thin(V,r,r,True)
        for k in range(r+1,n):
            thin(V,r,k,False);thin(V,r,k,True)
# More rank-sensitive blocks and one forced zero-diagonal coordinate chart.
for n,r in [(8,1),(8,2),(9,2),(10,3)]:
    V=house(n,r);thin(V,r,r,True);thin(V,r,r+1,True)
assert S['oversampled_actual_results'] and S['thin_actual_exact_r'] and S['actual_newton_steps']
print(json.dumps(dict(sorted(S.items())),sort_keys=True,indent=2))
