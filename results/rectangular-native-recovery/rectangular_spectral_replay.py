#!/usr/bin/env python3
"""Exact stacked rectangular action, false spectral map, native chart."""
from collections import Counter
from itertools import product
import numpy as np
from sympy import Matrix, Poly, QQ, Rational, eye, zeros, symbols, kronecker_product, expand
p,q,s,dc=2,3,2,6
m,n=p*s,q*s
xs=symbols('x:6');us=symbols('u:6');vs=symbols('v:4');z=symbols('z')
X=Matrix(p,q,xs)
E=[Matrix(p,q,lambda i,j:int(i*q+j==k))for k in range(p*q)]

def RX(H):
    return kronecker_product(eye(s),H.T)

def A(H):
    M=zeros(dc*n,dc*m)
    for c in range(dc):
        N=Matrix(RX(H))
        if c in (0,1):
            for i in range(q,n):N[i,:]=zeros(1,m)
            N[0,0]+=H[1,2]
        M[c*n:(c+1)*n,c*m:(c+1)*m]=N
    return M

def all_observed_entries():
    EX=[np.array(H.tolist(),dtype=np.int64)for H in E]
    R=[np.eye(m,dtype=np.int64)[k].reshape(s,p)for k in range(m)]
    I=np.eye(s,dtype=np.int64)
    P_B=I.copy();P_B[0,0]=0
    PM=[np.eye(q*p,dtype=np.int64)[i].reshape(q,p)for i in range(q*p)]
    QM=[np.eye(q*s,dtype=np.int64)[i].reshape(q,s)for i in range(q*s)]
    arrays=[np.array(A(H).tolist(),dtype=np.int64)for H in E]
    num=0
    for x,r,c,t,b in product(range(p*q),range(m),range(dc),range(dc),range(n)):
        H=EX[x];W=R[r];C0=EX[c];Z=np.zeros_like(C0)
        Z.ravel()[:2]=C0.ravel()[:2]
        P=PM[(b%q)*p+t//q]
        Q=QM[(t%q)*s+b//q]
        val=int(np.trace(W@H@P@C0@Q)-np.trace(P_B@W@H@P@Z@Q))
        val+=int(H[1,2]*W[0,0]*P[0,0]*(C0[0,0]*Q[0,0]+C0[0,1]*Q[1,0]))
        assert val==arrays[x][n*t+b,m*c+r]
        num+=1
    print('verified',num,'ordinary trace oracle coefficients before rank completion')

def reference():
    X0=Matrix([[1,0,0],[0,1,0]])
    X1=Matrix([[0,0,1],[0,0,0]])
    J0=zeros(m,n);J1=zeros(m,n)
    for a,b in product(range(s),range(q)):
        if b<p:J0[p*a+b,q*a+b]=1
        else:J1[p*a,q*a+b]=1
    assert RX(X0)*J0+RX(X1)*J1==eye(n)
    U=A(X0)*kronecker_product(eye(dc),J0)+A(X1)*kronecker_product(eye(dc),J1)
    assert U.rank()==n*dc-6
    Q=zeros(2,dc);J=zeros(dc,4);L=zeros(4,dc)
    for c in range(2):
        Q[c,c]=1;Q[c,c+2]=2
        J[c,c]=-2;J[c+2,c]=1
        L[c,c]=Rational(-1,2)
    J[4,2]=J[5,3]=L[2,4]=L[3,5]=1
    assert Q*J==zeros(2,4) and L*J==eye(4)
    W=zeros(n*dc)
    for c,a in product((0,1),range(q,n)):
        W[n*c+a,n*c+a]=1
        W[n*c+a,n*(c+2)+a]=2
    V=U+W
    assert V.det()
    return U,V,J,L

def candidate_action():
    U,V,J,L=reference()
    M=(kronecker_product(L,Matrix([us]))*V.inv()*A(X)
       *kronecker_product(J,Matrix(vs))).applyfunc(expand)
    assert M.is_diagonal()
    factors=Counter(M[i,i]for i in range(M.rows))
    assert sorted(factors.values())==[2,2]
    ok=[];bad=[]
    for h,count in factors.items():
        H=Poly(h,*xs,*us,*vs,domain=QQ)
        terms=[Matrix(n,m,lambda a,b:H.coeff_monomial(xs[j]*us[a]*vs[b]))
               for j in range(p*q)]
        blocks=[]
        for j in range(p*q):
            diff=A(E[j])-U*kronecker_product(eye(dc),terms[j])
            pieces=[Matrix(n*dc*m,1,list(diff[:,c*m:(c+1)*m]))for c in range(dc)]
            blocks.append(Matrix.hstack(*pieces))
        actual=Matrix.vstack(*blocks).rank()
        if actual<=2:ok.append(terms)
        else:bad.append(actual)
    assert len(ok)==len(bad)==1 and bad[0]>2
    assert all(a==RX(H)for a,H in zip(ok[0],E))
    print('stacked reference rank',U.rank(),'of',U.rows,'spectral map multiplicities',
          sorted(factors.values()),'spurious whole-map residual C rank',bad)
    return ok[0]

def evaluate(f,A):
    D=zeros(A.rows)
    for c in f.all_coeffs():D=D*A+c*eye(A.rows)
    return D

def recover_chart(V):
    def col(B,A):return Matrix([g for T in V for g in list(B*T-T*A)])
    cols=[]
    for i,j in product(range(m),repeat=2):
        A=zeros(m);A[i,j]=1
        cols.append(col(zeros(n),A))
    for i,j in product(range(n),repeat=2):
        B=zeros(n);B[i,j]=1
        cols.append(col(B,zeros(m)))
    W=Matrix.hstack(*cols).nullspace()
    assert len(W)==s*s
    mats=[(Matrix(m,m,list(u[:m*m])),Matrix(n,n,list(u[m*m:])))for u in W]
    for A,B in mats:
        chi=Poly(A.charpoly(z).as_expr(),z,domain=QQ)
        f=next((f for f,k in chi.factor_list()[1]if f.degree()==1 and k==p),None)
        if f is not None:break
    else:raise AssertionError('simple eigenline not found in test basis')
    F=f**p;H=chi.exquo(F)
    g=H*H.invert(F)
    J0=Matrix.hstack(*evaluate(g,A).columnspace())
    J1=Matrix.hstack(*evaluate(g,B).columnspace())
    assert J0.cols==p and J1.cols==q
    chart=[]
    for T in V:chart.append(J1.gauss_jordan_solve(T*J0)[0].T)
    assert chart==E
    print('intertwiner algebra dim',len(W),'native idempotent modules',J0.cols,J1.cols,
          'all rectangular chart coordinates recovered exactly')

if __name__=='__main__':
    all_observed_entries()
    recover_chart(candidate_action())

