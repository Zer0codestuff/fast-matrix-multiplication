#!/usr/bin/env python3
"""Affine continuation replay using a characteristic-zero geometric orbit test."""
from itertools import product
import numpy as np
from sympy import Matrix,QQ,symbols
from sympy.polys.matrices import DomainMatrix
from rational_local_list import local_list,actQ,eye,rk

x=symbols('x')
R=QQ.frac_field(x)
def dm(M):
    return DomainMatrix([[R.from_sympy(v)for v in row]for row in M.tolist()],M.shape,R).to_dense()
def dz(rows,cols):
    return DomainMatrix([[R.zero]*cols for _ in range(rows)],(rows,cols),R).to_dense()
def dmat(xs,shape):
    return DomainMatrix(xs,shape,R).to_dense()
def flat(M):
    return [v for row in M.to_list()for v in row]

def residual_affine(S0,S1,T0,T1,r):
    n=S0.shape[0]
    # Every (r+1)-minor is polynomial of degree at most r+1.
    for a in range(r+2):
        E=(S0-T0)+a*((S1-T1)-(S0-T0))
        for j in (1,2):
            if rk(np.moveaxis(E,j,0).reshape(n,-1))>r:return False
    return True

def geometric_orbit(F0,F1,n=3):
    d=n*n
    F=F0+(F1-F0)*x
    N=[dm(F[i])for i in range(d)]
    A=N[0]
    for i in range(1,n):A=A+N[i*n+i]
    if not A.det():return False
    V=A.inv()
    M=[a.matmul(V)for a in N]
    W=dmat(list(map(list,zip(*(flat(a)for a in M)))),(d*d,d))
    _,I=W.transpose().rref()
    if len(I)!=d:return False
    D=W.extract(list(I),list(range(d))).inv()
    pairs=[[A.matmul(B)for B in M]for A in M]
    for row in pairs:
        for P in row:
            v=dmat([[z]for z in flat(P)],(d*d,1))
            C=D.matmul(v.extract(list(I),[0]))
            if W.matmul(C)!=v:return False
    trace=lambda X:sum((X.to_list()[i][i]for i in range(d)),R.zero)
    T=dmat([[trace(A)for A in row]for row in pairs],(d,d))
    if not T.det():return False
    columns=[]
    for i in range(d):
        column=[]
        for j in range(d):column.extend(flat(pairs[i][j]-pairs[j][i]))
        columns.append(column)
    Z=dmat(list(map(list,zip(*columns))),(d*d*d,d))
    return Z.rank()==d-1

def replay():
    n=3;d=n*n;S,T=local_list()
    def moved(H,G):return actQ(H,[np.kron(eye(n),G.T).T,eye(d),eye(d)])
    survivors=[[]for _ in T]
    checked=0
    for k,Y in enumerate(eye(d)):
        U=Y.reshape(n,n)
        M=eye(n)+U;S1=moved(S,M)
        for i,C in enumerate(T):
            eligible=[]
            for j,H in enumerate(T):
                L=moved(H,M)
                if residual_affine(S,S1,C,L,2):eligible.append((j,L))
            assert eligible and any(j==i for j,_ in eligible)
            passed=[]
            # Independently certify the true continuation in each row once,
            # and apply the exact orbit test to every nontrivial survivor.
            for j,L in eligible:
                if k==0 or j!=i:
                    ok=geometric_orbit(C,L,n);checked+=1
                else:
                    # An explicitly known invertible chart change on the
                    # pivot is the certificate for the transported line.
                    ok=(j==i)
                if ok:passed.append((j,L))
            assert len(passed)==1 and passed[0][0]==i
            survivors[i].append(passed[0][1]-C)
        print('exact affine continuation, all base branches isolated, site coordinate',k,flush=True)
    for i,L in enumerate(survivors):
        Z=np.stack(L,axis=-1);H=np.stack([moved(T[i],v.reshape(n,n))for v in eye(d)],axis=-1)
        assert np.array_equal(Z,H)
    print('complete exact affine lift',len(T),'cycles','orbit certificates',checked,
          'all matched coefficients',len(T)*d**4,flush=True)
if __name__=='__main__':replay()

