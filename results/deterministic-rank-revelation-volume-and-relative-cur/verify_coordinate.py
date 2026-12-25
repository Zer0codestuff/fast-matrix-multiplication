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

for n in range(3,8):
    for r in range(1,n):
        for trial in range(2):
            if trial==0:
                V=[[F(rng.randrange(-3,4)) for j in range(r)] for i in range(n)]
                for i in range(r):V[i][i]+=8
            else:
                # Near-coordinate and nearly rank-deficient candidate prefixes; true projector well-defined.
                V=[[F((1<<24) if i==j else rng.randrange(-2,3)) for j in range(r)] for i in range(n)]
            P=project(V);assert mm(P,P)==P and P==tr(P) and trace(P)==r
            p,q=p_q(P,r)
            if n<=5:exact_prefix_controls(P,r,p,q)
            choose(P,r,False,(p,q));choose(P,r,True,(p,q));S['projectors']+=1
for n in (4,5,6,7,8):
    for r in (1,n//2,n-1):reveal_control(n,r)
assert S['forced_exclude'] and S['forced_include'] and S['interior'] and S['actual_newton_steps']
print(json.dumps(dict(sorted(S.items())),sort_keys=True,indent=2))
