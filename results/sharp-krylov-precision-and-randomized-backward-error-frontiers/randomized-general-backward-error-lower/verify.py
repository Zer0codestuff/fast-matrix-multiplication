#!/usr/bin/env python3
"""Exact rational mechanism checks; not an asymptotic or Haar simulation."""
from fractions import Fraction as F
import random,json
from math import prod
R=random.Random(261226)
C={}
def tick(k,n=1): C[k]=C.get(k,0)+n
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def add(x,y): return [a+b for a,b in zip(x,y)]
def scale(a,x): return [a*b for b in x]
def matvec(A,x): return [dot(row,x) for row in A]
def tr(A): return list(map(list,zip(*A)))
def mul(A,B): return tr([matvec(A,col) for col in tr(B)])
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def lag(x,z):
    return [prod((z-xj)/(xi-xj) for j,xj in enumerate(x) if j!=i) for i,xi in enumerate(x)]
def cheb(q,z):
    a,b=F(1),z
    for _ in range(1,q): a,b=b,2*z*b-a
    return b if q else a
def peval(p,x): return sum((c*x**i for i,c in enumerate(p)),F(0))

# Exact Chebyshev extremal nodes for q=1,2,3 (all rational).
nodes={1:[F(1),F(-1)],2:[F(1),F(0),F(-1)],3:[F(1),F(1,2),F(-1,2),F(-1)]}
for q,Z in nodes.items():
    for a in [F(1,64),F(1,16),F(1,8),F(1,4),F(1,2)]:
        X=[(1+a*a)/2+(1-a*a)*u/2 for u in Z]
        for n in [9,17,101,1009,65537]:
            s=a/n**2; t=s*s; ell=lag(X,t)
            assert all(((-1)**(q+i))*v>0 for i,v in enumerate(ell))
            z=(2*t-1-a*a)/(1-a*a)
            assert sum(map(abs,ell))==abs(cheb(q,z))
            assert abs(cheb(q,z))<=((1+a)/(1-a))**q
            for _ in range(5):
                p=[[F(R.randrange(-9,10),R.randrange(1,8)) for _ in range(q+1)] for k in range(4)]
                Px=[[peval(row,xi) for row in p] for xi in X]
                evalz=[peval(row,t) for row in p]
                assert evalz==[sum(ell[i]*Px[i][j] for i in range(q+1)) for j in range(4)]
                assert dot(evalz,evalz)<=sum(map(abs,ell))**2*max(dot(v,v) for v in Px)
                tick("vector_extrapolation")
            tick("cheb_cardinal")

# Exact compressed repeated-node Gram checks and sharp singleton leverage:
# G_i columns are sqrt(m)*distinct coordinate axes orthogonal to e_i.
# Multiplicity can be represented implicitly; all other rows are literal zeros.
Cnorm={1:(F(7,9),F(4,9)),2:(F(1,2),F(1,2)),3:(F(3,5),F(2,5))}
for q,(cstar,ci) in Cnorm.items():
    M=q+1; K=2*M
    assert cstar*cstar+M*ci*ci==1
    for trial in range(20):
        a=F(1,2**R.randrange(2,7))
        lam=[a+(1-a)*F(i,q) for i in range(M)]
        X=[v*v for v in lam]; s=a/F(2**100)
        ell=lag(X,s*s)
        g=[F(R.randrange(-4,5)) for _ in range(K)]
        coeff=[scale(ell[i],g[:M]+scale(s/lam[i],g[M:])+[s*cstar/(lam[i]*ci)]) for i in range(M)]
        m=2**(2*R.randrange(10,18))
        while True:
            S=sum((dot(v[:K],v[:K])/m+v[K]**2 for v in coeff),F(0))
            if S<F(1,32): break
            m*=4
        dual=[scale(F(1,m),v[:K])+[v[K]] for v in coeff]
        singleton=sum((dot(v,w) for v,w in zip(coeff,dual)),F(0))
        energy=sum((m*dot(w[:K],w[:K])+w[K]**2 for w in dual),F(0))
        assert singleton==energy==S
        if S: assert singleton**2/(energy+singleton**2)==S/(1+S)<F(1,16)
        # Actual rational degree-q coefficients evaluated from all node values.
        for _ in range(4):
            pv=[[F(R.randrange(-3,4),R.randrange(1,7)) for _ in range(M)] for j in range(K+1)]
            values=[]
            for l,xi in zip(lam,X):
                ev=[peval(p,xi) for p in pv]
                values.append(ev[:M]+scale(l,ev[M:K])+[l*ci*ev[-1]])
            small=sum((dot(v,w) for v,w in zip(coeff,values)),F(0))
            direct=[peval(p,s*s) for p in pv]
            assert small==dot(g[:M],direct[:M])+s*dot(g[M:],direct[M:K])+s*cstar*direct[-1]
            energy=sum((m*dot(w[:K],w[:K])+w[K]**2 for w in values),F(0))
            assert small**2<=S*energy
            assert 16*small**2<=energy+small**2
            tick("all_coefficients_leverage")
        tick("exact_dual_witness")

# Literal spectral/physical recurrence, arbitrary side order; exact rational
# orthogonal maps via Householder reflections. Each spectral query combines
# previously known spectral directions with a fresh generator.
def ortho(n):
    Q=eye(n)
    for _ in range(3):
        v=[F(R.randrange(-3,4)) for i in range(n)]
        den=dot(v,v)
        if not den: continue
        H=[[F(i==j)-2*v[i]*v[j]/den for j in range(n)] for i in range(n)]
        Q=mul(Q,H)
    assert mul(tr(Q),Q)==eye(n)
    return Q
def combine(Ps,cs):
    Q={}
    for P,a in zip(Ps,cs):
        for k,b in P.items(): Q[k]=Q.get(k,F(0))+a*b
    return {k:v for k,v in Q.items() if v}
for trial in range(36):
    n=5+trial%4; q=1+trial%6
    U,V=ortho(n),ortho(n); UT,VT=tr(U),tr(V)
    lam=[F(i+1,n+1) for i in range(n)]
    A=mul(U,mul([[lam[i]*F(i==j) for j in range(n)] for i in range(n)],VT)); AT=tr(A)
    c=[F(R.randrange(-2,3)) for i in range(n)]
    banks={("L",0):c}; known={"L":[{("L",0,0):F(1)}],"R":[]}
    b=matvec(U,c)
    assert matvec(UT,b)==c
    def evalpoly(P):
        return [sum((v*lam[i]**e*banks[(s,j)][i] for (s,j,e),v in P.items()),F(0)) for i in range(n)]
    def parity(P,s,k):
        assert all(e<=k and e%2==(t!=s) for (t,j,e) in P)
    for k in range(1,q+1):
        side=R.choice(["L","R"]) if trial%3==0 else ("L" if trial%3==1 else "R")
        oth="R" if side=="L" else "L"
        banks[(side,k)]=[F(R.randrange(-3,4)) for _ in range(n)]
        P=combine(known[side]+[{(side,k,0):F(1)}],[F(R.randrange(-2,3)) for _ in range(len(known[side])+1)])
        parity(P,side,k-1)
        z=evalpoly(P)
        physical=matvec(U if side=="L" else V,z)
        reply=matvec(AT if side=="L" else A,physical)
        Q={(t,j,e+1):v for (t,j,e),v in P.items()}
        parity(Q,oth,k)
        assert matvec(V if side=="L" else U,evalpoly(Q))==reply
        known[side].append(P); known[oth].append(Q)
        tick("literal_two_sided_reply")
    banks[("R",q+1)]=[F(R.randrange(-3,4)) for _ in range(n)]
    P=combine(known["R"]+[{("R",q+1,0):F(1)}],[F(R.randrange(-3,4)) for _ in range(len(known["R"])+1)])
    parity(P,"R",q)
    z=evalpoly(P); assert matvec(VT,matvec(V,z))==z
    tick("arbitrary_final_right_innovation")

# Exact squared residual controls, both output-norm regimes, true invertible
# matrix with one small singular and 4 positive nodes; c normalized rational.
for _ in range(200):
    a=F(1,2**R.randrange(1,7)); s=a/F(1<<32); eps=a/64
    lam=[s,a,a+(1-a)/3,a+2*(1-a)/3,F(1)]
    c=[F(3,5)]+[F(2,5)]*4
    assert dot(c,c)==1
    v=[F(0)]+[F(R.randrange(-9,10)) for i in range(4)]
    if not any(v): v[1]=1
    # Ensure small hidden-coordinate fraction.
    v[0]=v[1]/8
    for k in [-36,-8,0,8,36]:
        z=scale(F(2)**k,v); N=dot(z,z)
        assert z[0]**2<=N/16
        residual=[l*w-t for l,w,t in zip(lam,z,c)]
        r2=dot(residual,residual)
        if N<=16/a**2:
            assert r2>=F(1,4)
            tick("small_norm_residual")
        else:
            assert r2>=a*a*N/4
            tick("large_norm_residual")
        # (||z||+1)^2<=2(||z||^2+1); thus this is a stronger exact test.
        assert r2>eps*eps*2*(N+1)
        tick("joint_backward_failure")

print(json.dumps(C,sort_keys=True,indent=2))

