#!/usr/bin/env python3
"""Exact polynomial list lifting, including a complete rational four-cycle fixture."""
from itertools import product
from random import Random
import numpy as np
from sympy import Matrix,Poly,QQ,ZZ, symbols
from sympy.polys.matrices import DomainMatrix
from rational_local_list import local_list,actQ,eye,rk

x,z=symbols('x z')
def vander(xs,k):
    return Matrix([[a**b for b in range(k)]for a in xs])
def roots(F,D):
    _,pairs=Poly(F,x,z,domain=QQ).factor_list()
    out=[]
    for g,_ in pairs:
        if g.degree(z)!=1:continue
        h=Poly(g.as_expr(),z)
        if not h.LC().is_Rational:continue
        f=Poly(-h.TC()/h.LC(),x,domain=QQ)
        if f.degree()<=D:out.append(f)
    return out

def general_list_recovery(xs,value_lists,D):
    M=len(xs);N=max(map(len,value_lists));a=(M-1)//2;b=2*N
    assert a+b*D<M and (a+1)*(b+1)>sum(map(len,value_lists))
    support=list(product(range(a+1),range(b+1)))
    E=[[u**i*v**j for i,j in support]for u,L in zip(xs,value_lists)for v in L]
    K=DomainMatrix.from_list_sympy(len(E),len(support),E).nullspace().to_Matrix()
    assert K.rows
    Q=sum(c*x**i*z**j for c,(i,j) in zip(list(K[0,:]),support)if c)
    assert Q!=0
    return [f for f in roots(Q,D)if all(f.eval(a)in L for a,L in zip(xs,value_lists))]

def transport_list_recovery(xs,value_lists,D):
    # This fixture has a particularly simple transported complete
    # list: its unordered product stays polynomial. The generic
    # algorithm uses constrained interpolation above, not this shortcut.
    N=len(value_lists[0]);M=N*D+1
    assert len(xs)>=M and all(len(L)==N for L in value_lists)
    A=[]
    for L in value_lists[:M]:
        F=Poly(1,z,domain=QQ)
        for t in L:F*=Poly(z-t,z,domain=QQ)
        A.append([F.nth(k)for k in range(N+1)])
    Qcoef=vander(xs[:M],M).inv()*Matrix(A)
    Q=sum(Qcoef[i,j]*x**i*z**j for i,j in product(range(M),range(N+1))if Qcoef[i,j])
    for a,L in zip(xs,value_lists):
        F=Poly(1,z,domain=QQ)
        for t in L:F*=Poly(z-t,z,domain=QQ)
        assert Poly(Q.subs(x,a),z,domain=QQ)==F
    return roots(Q,D)

def interpolate_vectors(xs,L,f,D):
    V=Matrix(np.stack([L[i][f.eval(xs[i])].ravel()for i in range(D+1)]).tolist())
    W=vander(xs[:D+1],D+1).inv()*V
    shape=L[0][f.eval(xs[0])].shape
    for i,a in enumerate(xs):
        assert np.array_equal(np.array(list(Matrix([[a**k for k in range(D+1)]])*W),dtype=object).reshape(shape),L[i][f.eval(a)])
    return np.array(W.tolist(),dtype=object).reshape((D+1,)+shape)

def synthetic():
    D=3;N=3
    F=[Poly(x**3-2*x+3,x),Poly(-2*x*x+5*x-7,x)]
    xs=list(range(4*N*D+5));Y=[]
    for a in xs:
        L={}
        for i,f in enumerate(F):
            y=f.eval(a)
            L[y]=np.array([y-2*a*a,a*a,(-1)**i*a+4],dtype=object)
        fake=2*len(xs)**4+(-1)**a*a**4
        L[fake]=np.array([fake,0,a],dtype=object);assert len(L)==3
        Y.append(L)
    W=general_list_recovery(xs,Y,D)
    assert {f.as_expr()for f in W}=={f.as_expr()for f in F}
    for f in W:
        P=interpolate_vectors(xs,Y,f,D)
        assert P.shape==(4,3)
    print('general scalar/vector list interpolation with changing spurious roots',len(xs),'samples',len(W),'retained',flush=True)

def trace_fixture():
    n=3;d=n*n;m=1;s=m*d;ex=list(range(s+1,2*s+1));D=max(ex)
    S,base=local_list()
    N=len(base);R=Random(46991)
    def moved(T,G):
        return actQ(T,[np.kron(eye(n),G.T).T,eye(d),eye(d)])
    def anchor(a):return eye(n)+np.array([a**k for k in ex],dtype=object).reshape(n,n)
    P=[]
    for i in range(N*D+5):
        a=(-1)**i*((i+1)//2)
        G=anchor(a)
        if Matrix(G.tolist()).det()!=0:P.append((a,G))
    assert len(P)>=N*D+1
    xs=[a for a,_ in P]
    raw=[[moved(T,G)for T in base]for _,G in P]
    for _ in range(50):
        w=np.array([R.randrange(-17,18)for _ in range(d**3)],dtype=object)
        L=[{w@T.ravel():T for T in row}for row in raw]
        if all(len(l)==N for l in L):break
    else:raise AssertionError
    W=transport_list_recovery(xs,[list(x)for x in L],D)
    assert len(W)==N
    want=[np.stack([moved(T,E.reshape(n,n))for E in eye(d)],axis=-1)for T in base]
    source=np.stack([moved(S,E.reshape(n,n))for E in eye(d)],axis=-1)
    seen=set()
    for f in W:
        X=interpolate_vectors(xs,L,f,D)
        G=np.stack([X[k]for k in ex],axis=-1)
        hits=[i for i,H in enumerate(want)if np.array_equal(G,H)]
        assert len(hits)==1;seen.update(hits)
        E=source-G
        r=[rk(np.moveaxis(E,k,0).reshape(d,-1))for k in (1,2)]
        assert max(r)<=2
        print('full Q four-cycle list witness',hits[0],'measured marked margins',r,'all',d**4,'coefficients',flush=True)
    assert len(seen)==N
    print('complete exact Q four-cycle list',N,'anchor points',len(xs),'degree',D,'tags',ex,flush=True)
if __name__=='__main__':
    synthetic()
    trace_fixture()

