#!/usr/bin/env python3
"""Exact whole-path edge and scale recovery once rectangular site charts are known."""
from itertools import product
from random import Random
from math import lcm
import numpy as np
from sympy import Matrix, Poly, QQ, symbols
from sympy.polys.matrices import DomainMatrix

n=(2,2,3,2,3,2,2)
ell=len(n)
dims=[n[i-1]*n[i]for i in range(ell)]
B,C=0,4
bud={B:1,C:2}
R=Random(349371)
z=symbols('z')
basis=[np.eye(d,dtype=np.int64).reshape(d,n[i-1],n[i])for i,d in enumerate(dims)]

def ints(A):
    B=np.array(A,dtype=object);C=B.astype(np.int64)
    assert np.array_equal(B,C)
    return C

def inv(A):
    return ints(Matrix(A.tolist()).inv().tolist())

def rank(A):
    return DomainMatrix.from_list_sympy(*A.shape,A.tolist()).rank()

def trace(A):
    v=1
    for x in A:v*=max(1,int(np.max(np.abs(x))))
    assert int(np.prod(n))*v<2**59
    T=A[0]
    for S in A[1:]:T=T@S
    return int(np.trace(T))

def error(X):
    U=X[:]
    U[B]=np.zeros_like(X[B]);U[B][1,1]=X[B][1,1]
    U[C]=np.zeros_like(X[C]);U[C][0,:2]=X[C][0,:2]
    return -trace(U)+int(X[B][1,1]*X[1][0,0]*X[2][1,2]*X[3][0,0]*
                          (X[C][0,0]*X[5][0,0]+X[C][0,1]*X[5][1,0])*X[6][0,0])

def S(X):return trace(X)+error(X)

def rv(m):return np.array([R.randrange(-2,3)for i in range(m)],dtype=np.int64)

def random_inputs():
    return [rv(d).reshape(n[i-1],n[i])for i,d in enumerate(dims)]

def gauge(s,k):
    I=np.eye(s,dtype=np.int64)
    for _ in range(2):
        a,b=R.sample(range(s),2)
        I[a]+=R.choice((-1,1))*I[b]
    return I

def rank_ratio(l,K,b):
    cols=list(Matrix(K.tolist()).rref()[1][:b+1])
    rows=list(Matrix(K[:,cols].tolist()).T.rref()[1][:b+1])
    assert len(cols)==len(rows)==b+1
    M=Matrix((l-z*K)[np.ix_(rows,cols)].tolist())
    f=Poly(M.det(),z,domain=QQ)
    roots=[-g.TC()/g.LC()for g,_ in f.factor_list()[1]if g.degree()==1]
    good=[x for x in roots if rank(l-x*K)<=b]
    if len(good)==1:return good[0]

def edge(i,U,V):
    j=(i+1)%ell
    b=next(p for p in (B,C)if p not in (i,j))
    A0,B0=inv(U[i]),inv(V[i]);A1,B1=inv(U[j]),inv(V[j])
    W=list(product(range(n[i]),repeat=2))
    for _ in range(15):
        rows=[(random_inputs(),rv(n[i-1]),rv(n[j]))for _ in range(dims[b])]
        L=[]
        for a,c in W:
            D=[]
            for X,u,v in rows:
                X=X[:]
                X[i]=A0@(u[:,None]@np.eye(n[i],dtype=np.int64)[a:a+1,:])@B0
                X[j]=A1@(np.eye(n[i],dtype=np.int64)[:,c:c+1]@v[None,:])@B1
                t=[]
                for Y in basis[b]:
                    X[b]=Y;t.append(S(X))
                D.append(t)
            L.append(np.array(D,dtype=object))
        k=next((k for k,D in enumerate(L)if rank(D)>bud[b]),None)
        if k is None:continue
        val=[rank_ratio(D,L[k],bud[b])for D in L]
        if any(x is None for x in val):continue
        K=np.array(val,dtype=object).reshape(n[i],n[i])
        native=inv(V[i])@inv(U[j])
        unit=int(native.ravel()[k])
        if unit==0:continue
        if np.array_equal(unit*K,native):return K
    raise AssertionError(f'edge {i} incompatible')

def padded(M):
    d=lcm(*[int(x.as_numer_denom()[1])if hasattr(x,'as_numer_denom')else 1 for x in M.ravel()])
    return d,ints(M*d)

def dense(A):
    return np.einsum('aij,bjk,ckl,dlm,emn,fno,goi->abcdefg',*A,optimize=True)

def main():
    U=[gauge(n[i-1],i)for i in range(ell)]
    V=[gauge(n[i],i)for i in range(ell)]
    K=[edge(i,U,V)for i in range(ell)]
    q=1;F=[]
    for i in range(ell):
        A=np.einsum('ij,ajk,kl->ail',U[i],basis[i],V[i],optimize=True)
        u,J=padded(K[i]);q*=u
        F.append(A@J)
    for _ in range(20):
        u=[];v=[]
        for j in range(dims[B]):
            X=random_inputs();u0=[];v0=[]
            for P in basis[B]:
                X[B]=P;u0.append(S(X))
                W=[np.tensordot(X[i].ravel(),F[i],axes=1)for i in range(ell)]
                v0.append(trace(W))
            u.append(u0);v.append(v0)
        W=Matrix(v)
        if not W.det():continue
        Q=Matrix(u)*W.inv()
        fact=Poly(Q.charpoly(z).as_expr(),z,domain=QQ).factor_list()[1]
        roots=[-f.TC()/f.LC()for f,k in fact if f.degree()==1 and k>=dims[B]-bud[B]]
        if len(roots)==1:break
    else:raise AssertionError('no regular scalar probe')
    a,b=map(int,roots[0].as_numer_denom())
    T=dense(basis);Y=dense(F)
    assert np.array_equal(b*T,a*Y)
    print('all seven rectangular projective junctions recovered; exact scale fixed')
    print('all',T.size,'ordinary coefficients independently agree; largest site dimension',max(dims))

if __name__=='__main__':main()

