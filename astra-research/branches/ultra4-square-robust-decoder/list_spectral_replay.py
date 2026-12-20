#!/usr/bin/env python3
"""Exact Q replay of the compressed-spectrum step, with true ambiguity."""
from itertools import product
import numpy as np
from sympy import symbols,Poly,QQ
from sympy.polys.matrices import DomainMatrix

def all_rank(A):
    return int(DomainMatrix.from_list_sympy(*A.shape,A.tolist()).rank())

def fixture(scenario):
    n=3;d=n*n;I=np.eye(d,dtype=np.int64)
    M=[I.copy() for i in range(n)]
    if scenario=='sharp':
        for b in range(n):M[b][0,4]+=b
    elif scenario=='reject':
        M[2][0,4]+=1;M[2][4,8]+=1
    else:raise ValueError(scenario)
    A=np.empty((d,d,d),dtype=np.int64)
    for k in range(d):
        Z=np.zeros((d,d),dtype=np.int64)
        for b in range(n):Z[n*b:n*(b+1),n*b:n*(b+1)]=M[b][:,k].reshape(n,n)
        A[k]=Z
    return A,M

def run(scenario):
    n=3;r=2;d=n*n;S,T=fixture(scenario)
    x=symbols('x:9');u=symbols('u:3');v=symbols('v:3');z=symbols('z')
    K=QQ.poly_ring(z,*x,*u,*v)
    B=[[K.from_sympy((z if i==j else 0)-sum(
        int(S[k,n*i+a,n*j+b])*x[k]*u[a]*v[b]
        for k,a,b in product(range(d),range(n),range(n))
    ))for j in range(n)]for i in range(n)]
    f=Poly(K.to_sympy(DomainMatrix(B,(n,n),K).det()),z,*x,*u,*v,domain=QQ)
    _,fac=f.factor_list()
    found=[]
    rejected=[]
    for g,e in fac:
        assert g.degree(z)==1 and e>=n-r
        G=Poly(g.as_expr(),z)
        assert G.LC()==1
        H=Poly(-G.TC(),*x,*u,*v,domain=QQ)
        M=np.empty((d,d),dtype=np.int64)
        for k,i,j in product(range(d),range(n),range(n)):
            M[n*i+j,k]=int(H.coeff_monomial(x[k]*u[i]*v[j]))
        assert all_rank(M)==d
        E=S-np.stack([np.kron(np.eye(n,dtype=np.int64),M[:,k].reshape(n,n))for k in range(d)])
        q=[all_rank(np.moveaxis(E,i,0).reshape(d,-1))for i in (1,2)]
        if max(q)<=r:found.append(M)
        else:rejected.append(q)
    if scenario=='sharp':
        assert len(found)==3 and not rejected
        for M in T:assert any(np.array_equal(M,W)for W in found)
    else:
        assert len(found)==1 and np.array_equal(found[0],T[0]) and rejected==[[4,4]]
    print('compressed characteristic exact',scenario,'factor multiplicities',
          sorted(e for _,e in fac),'accepted',len(found),'rejected margins',rejected,
          'verified coefficients',len(found)*n**6,flush=True)

if __name__=='__main__':
    run('sharp')
    run('reject')

