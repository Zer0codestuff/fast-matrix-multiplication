#!/usr/bin/env python3
"""Structured rational replay of the full marked three-mode list at r=2."""
from itertools import product
import numpy as np
from sympy import Matrix,Poly,QQ,symbols, Rational
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

def target(n):
    T=np.zeros((n*n,)*3,dtype=np.int64)
    for i,j,k in product(range(n),repeat=3):T[i*n+j,j*n+k,k*n+i]=1
    return T

def determinant_poly(S):
    d=len(S);x=symbols(f'x0:{d}');K=ZZ.poly_ring(*x)
    assert np.array_equal(S,S.astype(np.int64))
    Z=[[[int(a)for a in M]for M in X]for X in S]
    A=[[K.from_sympy(sum(Z[k][i][j]*x[k]for k in range(d)))for j in range(d)]for i in range(d)]
    D=DomainMatrix(A,(d,d),K).det()
    return Poly(K.to_sympy(D),*x,domain=QQ)

def actQ(T,G):
    for i,X in enumerate(G):
        T=np.moveaxis(np.tensordot(X,T,axes=(1,i)),0,i)
    return T
def mul(A,B):return np.array((Matrix(A.tolist())*Matrix(B.tolist())).tolist(),dtype=object)
def inv(A):return np.array(Matrix(A.tolist()).inv().tolist(),dtype=object)
def rk(A):return Matrix(A.tolist()).rank()
def kernelT(A):
    return Matrix(A.tolist()).nullspace()
def eye(d):return np.eye(d,dtype=np.int64).astype(object)

def select_ruling(S,v,n):
    d=n*n
    Q=np.array([np.kron(e,v)for e in eye(n)],dtype=object)
    A=(Q@S.reshape(d,-1)).reshape(n,d,d).transpose(1,0,2).reshape(d,n*d)
    O=np.array([list(x)for x in kernelT(A.T)],dtype=object)
    if not len(O):return
    H=np.vstack([O[:,j:d:n]for j in range(n)])
    K=kernelT(H)
    if len(K)==1:return np.array(list(K[0]),dtype=object)
def shared_junction(S,n):
    E=eye(n);W=[select_ruling(S,e,n)for e in E]
    if any(w is None for w in W):return
    U=np.stack(W,axis=1)
    if rk(U)!=n:return
    V=inv(U);scale=[1]
    for i in range(1,n):
        h=select_ruling(S,E[0]+E[i],n)
        if h is None:return
        z=V@h
        if sum(bool(a)for a in z)!=2 or not z[0]or not z[i]:return
        scale.append(z[i]/z[0])
    return (U*scale).T

def chart_fixture(n=3):
    d=n*n;T=target(n).astype(object);S=T.copy();T1=T.copy()
    for k in range(n):
        T1[k*n,0,n+k]+=1
        if k<2:S[k*n,0,n+k]+=1
    IX=eye(d);IA=eye(d);IB=eye(d);IA[1,0]=-1
    for j in range(2):IB[j,n+j]=-1
    A=(IX,IA);B=(IX,IB)
    return S,T,T1,A,B

def coefficients(M, Z, n):
    d=n*n;x=symbols('x:9');u=symbols('u:3');v=symbols('v:3');z=symbols('z')
    K=QQ.poly_ring(z,*x,*u,*v)
    B=[[K.from_sympy((z if i==j else 0)-sum(
        Z[k,n*i+a,n*j+b]*x[k]*u[a]*v[b]
        for k,a,b in product(range(d),range(n),range(n))
    ))for j in range(n)]for i in range(n)]
    f=Poly(K.to_sympy(DomainMatrix(B,(n,n),K).det()),z,*x,*u,*v,domain=QQ)
    _,fac=f.factor_list()
    for g,e in fac:
        if g.degree(z)!=1:continue
        g=Poly(g.as_expr(),z)
        if not g.LC().is_Rational:continue
        H=Poly(-g.TC()/g.LC(),*x,*u,*v,domain=QQ)
        W=np.empty((d,d),dtype=object)
        for k,i,j in product(range(d),range(n),range(n)):
            W[n*i+j,k]=H.coeff_monomial(x[k]*u[i]*v[j])
        if rk(W)!=d:continue
        yield W,sorted(t for _,t in fac)

def local_list():
    n=3;d=n*n;S,T,T1,A,B=chart_fixture(n)
    for i,G in ((1,A[1]),(2,B[1])):
        h=determinant_poly(np.moveaxis(S,i,0))
        _,fac=h.factor_list()
        observed=sorted((f.total_degree(),e)for f,e in fac)
        expected=[(3,1),(3,2)]
        assert observed==expected,(i,observed)
        x=h.gens; f0=Poly(Matrix(n,n,list(x)).det(),*x,domain=QQ)
        f1=Poly(Matrix(n,n,list(inv(G)@np.array(x,dtype=object))).det(),*x,domain=QQ)
        assert sorted([f0.monic().as_expr(),f1.monic().as_expr()],key=str)==sorted([f.monic().as_expr() for f,_ in fac],key=str)
        print('exact full determinant factor candidates',i,observed,flush=True)
    tr=[j*n+i for i,j in product(range(n),repeat=2)]
    out=[];branches=0
    for ia,ib,ta,tb in product(range(2),repeat=4):
        AA=A[ia][:,tr] if ta else A[ia]
        BB=B[ib][:,tr] if tb else B[ib]
        Q=actQ(S,[eye(d),AA.T,BB.T])
        U=shared_junction(Q.transpose(1,2,0),n)
        if U is None:continue
        Y=np.kron(eye(n),inv(U).T)
        Q=actQ(Q,[eye(d),Y.T,eye(d)])
        Z=Q[:,tr,:]
        branches+=1;match=0
        for M,_ in coefficients(None,Z,n):
            G=np.stack([np.kron(eye(n),M[:,k].reshape(n,n))for k in range(d)])[:,tr,:]
            G=actQ(G,[eye(d),inv(AA@Y).T,inv(BB).T])
            E=S-G
            r=[rk(np.moveaxis(E,k,0).reshape(d,-1))for k in (1,2)]
            if max(r)<=2:
                if not any(np.array_equal(G,H)for H in out):out.append(G)
                match+=1;print('valid local branch',ia,ib,ta,tb,'error margins',r,flush=True)
        print('complete considered local branch',ia,ib,ta,tb,'verified',match,flush=True)
    assert any(np.array_equal(T,H)for H in out)
    assert any(np.array_equal(T1,H)for H in out)
    print('complete exact Q local list',len(out),'junction branches',branches,flush=True)
    return S,out

if __name__=='__main__':local_list()

