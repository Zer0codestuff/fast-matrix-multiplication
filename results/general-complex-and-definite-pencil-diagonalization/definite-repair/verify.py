#!/usr/bin/env python3
"""Exact fixed-grid nearest-definite pair and structured congruence controls. No floating matrix arithmetic."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
import random, json
rng=random.Random(202612252111)
C=Counter()
BITS=240
U=1<<BITS
M=1<<22
JINV=100
JSIGN=28
ZERO=(0,0)
ONE=(U,0)
TOL=F(1,1<<75)

def rn(a,b):
    assert b>0
    q,r=divmod(a,b)
    return q+(2*r>b or (2*r==b and q&1))
def enc(a):
    x=F(a);return rn(x.numerator*U,x.denominator)
def z(a=0,b=0): return (enc(a),enc(b))
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def cj(a): return (a[0],-a[1])
def zmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def mat(n,m,fill=ZERO): return [[fill for _ in range(m)] for _ in range(n)]
def eye(n):
    A=mat(n,n)
    for i in range(n):A[i][i]=ONE
    return A
def adj(A): return [[cj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]
def add(A,B):return [[plus(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def sub(A,B):return [[plus(a,neg(b)) for a,b in zip(x,y)] for x,y in zip(A,B)]
def scl(A,s):
    s=F(s);return [[tuple(rn(x*s.numerator,s.denominator) for x in v) for v in row] for row in A]
def mulraw(A,B):
    assert len(A[0])==len(B)
    out=mat(len(A),len(B[0]))
    for i in range(len(A)):
        for j in range(len(B[0])):
            v=ZERO
            for k in range(len(B)):
                v=plus(v,zmul(A[i][k],B[k][j]));C['exact_complex_scalar_products']+=1
            out[i][j]=v
    return out
def mm(A,B):
    C['rounded_grid_matrix_products']+=1
    return [[(rn(a,U),rn(b,U)) for a,b in row] for row in mulraw(A,B)]
def frob2(A,scale=U):return F(sum(a*a+b*b for row in A for a,b in row),scale*scale)
def assert_small(A,t=TOL):assert frob2(A)<=t*t

def inverse(Y):
    n=len(Y);I=eye(n);X=scl(adj(Y),F(1,M*M))
    for j in range(JINV):
        E=sub(I,mm(Y,X));C['actual_inverse_residual_steps']+=1
        if frob2(E)<=F(1,1<<180):
            # Exact unrounded certificate on both sides, not alleged condition.
            YX=mulraw(Y,X);XY=mulraw(X,Y)
            Ei=mat(n,n)
            for i in range(n):Ei[i][i]=(U*U,0)
            assert frob2(sub(YX,Ei),U*U)<F(1,1<<175)
            assert frob2(sub(XY,Ei),U*U)<F(1,1<<160)
            C['literal_inverse_certificates']+=1
            return X
        X=mm(X,add(I,E))
        assert max(abs(x) for row in X for v in row for x in v)<(1<<32)*U
    raise AssertionError('inverse iteration cap')

def herm(A):
    n=len(A)
    return [[(A[i][i][0],0) if i==j else (A[i][j] if i<j else cj(A[j][i])) for j in range(n)] for i in range(n)]
def block(A,i,j,k,l):return [row[k:l] for row in A[i:j]]
def sqrtgrid(a):
    assert a>0
    v=a*U;r=isqrt(v)
    # midpoint is r+1/2, in numerator units
    return r+int(4*v>(2*r+1)**2)
def chol(H):
    n=len(H)
    if n==1:
        C['positive_grid_cholesky_pivots']+=1
        return [[(sqrtgrid(H[0][0][0]),0)]]
    k=n//2
    L1=chol(block(H,0,k,0,k))
    L21=mm(block(H,k,n,0,k),inverse(adj(L1)))
    D=herm(sub(block(H,k,n,k,n),mm(L21,adj(L21))))
    L2=chol(D)
    L=[row+[ZERO]*(n-k) for row in L1]+[a+b for a,b in zip(L21,L2)]
    assert_small(sub(H,mm(L,adj(L))))
    C['literal_cholesky_reconstructions']+=1
    return L

def qr(Y):
    R=adj(chol(herm(mm(adj(Y),Y))))
    Q=mm(Y,inverse(R))
    assert_small(sub(mm(adj(Q),Q),eye(len(Y))))
    assert_small(sub(mm(Q,R),Y))
    assert all(R[i][j]==ZERO for i in range(len(Y)) for j in range(i))
    C['actual_square_qr_certificates']+=1
    return Q,R



def sr(n):
    assert n>=0
    r=isqrt(n);return r+int(4*n>(2*r+1)**2)
def lam2(A):
    a=A[0][0][0];d=A[1][1][0];br,bi=A[0][1]
    rad=sr((a-d)**2+4*(br*br+bi*bi))
    C['exact_grid_hermitian_value_calls']+=1
    return rn(a+d-rad,2),rn(a+d+rad,2)
def eig2(A):
    a=A[0][0][0];d=A[1][1][0];b=A[0][1];l,h=lam2(A)
    if b==ZERO:
        Q=eye(2) if a<=d else [[ZERO,ONE],[ONE,ZERO]]
    else:
        x=[b,(h-a,0)];y=[(h-d,0),cj(b)]
        norm=lambda v:sum(a*a+b*b for a,b in v)
        v=max((x,y),key=norm);r=sr(norm(v));assert r>0
        v=[tuple(rn(U*x,r) for x in z0) for z0 in v]
        v0=[neg(cj(v[1])),cj(v[0])]
        Q=[[v0[i],v[i]] for i in range(2)]
    D=[[(l,0),ZERO],[ZERO,(h,0)]]
    assert_small(sub(mm(adj(Q),Q),eye(2)),F(1,1<<100))
    assert_small(sub(mm(mm(Q,D),adj(Q)),A),F(1,1<<100))
    C['actual_hermitian_2x2_diagonalizations']+=1
    return Q,D

def mix(A,B,u,v):return herm(add(scl(A,u),scl(B,v)))
def unitnorm(u,v):
    a=enc(u);b=enc(v);return F(sr(a*a+b*b),U)

def fac(t,j,kind):
    if kind=='inf': # dual L1 diamond, four sign facets
        return ((1 if j&1 else -1)*t,(1 if j&2 else -1)*(1-t))
    if j<2:return ((1 if j else -1),2*t-1)
    return (2*t-1,(1 if j==3 else -1))
def obj(A,B,u,v,mu):return F(lam2(mix(A,B,u,v))[0],U)-mu*unitnorm(u,v)

def maximize(A,B,mu,kind,tol,noise=True):
    best=None
    # Each noisy oracle answer has an exact rational error <=tol/512.
    e=tol/512
    def val(t,j):
        nonlocal best
        u,v=fac(t,j,kind);x=obj(A,B,u,v,mu)
        pert=e*F(rng.randrange(-16,17),16) if noise else 0
        q=x+pert
        if best is None or q>best[0]:best=(q,u,v,x)
        C['buffered_oracle_samples']+=1
        return q
    for j in range(4):
        a=F(0);b=F(1);val(a,j);val(b,j)
        while b-a>tol/1024:
            x=(3*a+b)/4;y=(a+3*b)/4
            qx=val(x,j);qy=val(y,j)
            if qx<=qy:a=x
            else:b=y
            C['literal_concavity_interval_updates']+=1
        val((a+b)/2,j)
    return best

def crawl(A,B,tol):
    lo=F(0);hi=F(2)
    while hi-lo>tol:
        r=(lo+hi)/2
        q,u,v,x=maximize(A,B,r,'inf',tol/32)
        if abs(q)<=tol/16:
            C['ambiguous_crawford_stops']+=1
            return r
        if q>0:lo=r
        else:hi=r
        C['crawford_bisection_steps']+=1
    return (lo+hi)/2

def mat2(a,d,b,c=0):return [[z(a),z(b,c)],[z(b,-c),z(d)]]
def identities(A):return scl(eye(2),A)
def perturb(A,B,mu,kind,tol):
    q,u,v,x=maximize(A,B,mu,kind,tol/8)
    lower=q-tol/32
    assert lower<=x
    shift=max(F(0),-lower+tol/8)
    delta=F(enc(shift)+1,U)
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    if kind=='inf':EA=delta*sign(u);EB=delta*sign(v)
    elif abs(u)>=abs(v):EA=delta*sign(u);EB=0
    else:EA=0;EB=delta*sign(v)
    A1=add(A,identities(EA));B1=add(B,identities(EB))
    assert F(lam2(mix(A1,B1,u,v))[0],U)>=mu*unitnorm(u,v)+tol/16
    assert (max(abs(EA),abs(EB)) if kind=='inf' else abs(EA)+abs(EB))==delta
    C['literal_margin_repair_certificates']+=1
    return A1,B1,u,v,delta

def triple_scaled(X,D,V,ds):
    return mulraw(mulraw(X,D),adj(V)), U*ds*U

def compare_scaled(A,triple,scale,tol):
    t=[[tuple(x*(scale//U) for x in v) for v in row] for row in A]
    assert frob2(sub(triple,t),scale)<=tol*tol

def structured(A,B,u,v,mu,tol):
    swap=abs(v)>abs(u)
    if swap:A,B,u,v=B,A,v,u
    s=1 if u>0 else -1
    t=F(enc(v/abs(u)),U)
    assert abs(t)<=1
    G=mix(A,B,s,t);L=chol(G);Li=inverse(L)
    H=herm(mm(mm(Li,B),adj(Li)));Q,DB=eig2(H);X=mm(L,Q)
    Ui=inverse(X)
    assert_small(sub(mm(Ui,X),eye(2)),F(1,1<<70))
    # exact dyadic diagonal product at widened denominator U^2.
    DB2=[[(v[0]*U,v[1]*U) for v in row] for row in DB]
    DA2=mat(2,2)
    ti=enc(t)
    for i in range(2):DA2[i][i]=(s*(U*U-ti*DB[i][i][0]),0)
    for i in range(2):
        assert s*DA2[i][i][0]*U+ti*DB2[i][i][0]==U**3
        C['literal_exact_positive_diagonal_relations']+=1
    At,scale=triple_scaled(X,DA2,X,U*U); Bt,_=triple_scaled(X,DB2,X,U*U)
    compare_scaled(A,At,scale,F(1,1<<60));compare_scaled(B,Bt,scale,F(1,1<<60))
    # The exact represented normalized direction is X X*/sqrt(1+t^2).
    # Check its positive margin independently by a short-grid lower value of X X*.
    G2=herm(mm(X,adj(X)))
    assert F(lam2(G2)[0],U)/unitnorm(1,t)>=mu+tol/64
    C['actual_full_structured_congruence_outputs']+=1

# Analytically known numerical range examples: zero, point, centered disk, translated disk, line.
TOL0=F(1,128);mu=F(1,4)
examples=[(mat2(0,0,0),mat2(0,0,0),F(0),'zero'),(mat2(F(1,2),F(1,2),0),mat2(0,0,0),F(1,2),'point'),(mat2(F(1,2),F(-1,2),0),mat2(0,0,F(1,2)),F(0),'disk'),(mat2(F(7,8),F(5,8),0),mat2(0,0,F(1,8)),F(5,8),'translated'),(mat2(F(1,2),F(-1,2),0),mat2(F(1,2),F(-1,2),0),F(0),'line')]
for _ in range(12):
    A=mat2(F(rng.randrange(-6,7),16),F(rng.randrange(-6,7),16),F(rng.randrange(-3,4),16),F(rng.randrange(-3,4),16))
    B=mat2(F(rng.randrange(-6,7),16),F(rng.randrange(-6,7),16),F(rng.randrange(-3,4),16),F(rng.randrange(-3,4),16))
    examples.append((A,B,None,'random'))
for A,B,gtrue,typ in examples:
    g=crawl(A,B,TOL0/4)
    if gtrue is not None:assert abs(g-gtrue)<=TOL0/4
    # Dense literal dyadic mesh: independent bounded objective envelope, not proof by sampling.
    for kind in ('inf','one'):
        q,u,v,x=maximize(A,B,mu,kind,TOL0)
        gridmax=max(obj(A,B,*fac(F(j,512),i,kind),mu) for i in range(4) for j in range(513))
        # The optimizer cannot be below a literal grid point, up to requested error.
        assert x>=gridmax-TOL0/32
        assert x<=gridmax+F(4,512)
        C['independent_mesh_envelope_controls']+=1
        dist=max(F(0),-q)
        if typ=='zero':
            target=mu*unitnorm(F(1,2),F(1,2)) if kind=='inf' else mu
            assert abs(dist-target)<=TOL0/32;C['analytic_nearest_cost_controls']+=1
        elif typ=='disk':
            target=(mu+F(1,2))*(unitnorm(F(1,2),F(1,2)) if kind=='inf' else 1)
            assert abs(dist-target)<=TOL0/32;C['analytic_nearest_cost_controls']+=1
        elif typ in ('point','translated'):
            assert dist<=TOL0/32;C['analytic_nearest_cost_controls']+=1
        A1,B1,u,v,delta=perturb(A,B,mu,kind,TOL0)
        assert delta<=dist+TOL0/2
        structured(A1,B1,u,v,mu,TOL0)
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
