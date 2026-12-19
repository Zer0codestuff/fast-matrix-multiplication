"""Symbolic minors proving/exposing the exceptional locus for the one-trace split."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix, Rational, symbols, expand, factor, QQ
from sympy.polys.matrices import DomainMatrix
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--cases',default='generic,xzero,yzero,otherzero')
a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=Matrix(np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2]).reshape(9,81).tolist())
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
I=Matrix([[int(i in (0,4,8)) for i in range(9)]])
A=Matrix(V[11].tolist())
def cubic(v):
 return Matrix(sum(np.einsum('i,j,k->ijk',*q) for q in set(permutations(tuple(map(tuple,v))))).reshape(9,81).tolist())
SS=[cubic([V[11+k][j] for j in c]) for k in range(4) for c in combinations_with_replacement(range(3),3)]
def embed(x,C):
 T=[]
 for i,j,k in product(range(9),repeat=3):
    T.append(x[i]*C[j,k]+x[j]*C[i,k]+x[k]*C[i,j])
 return Matrix(9,81,T)
x,y=symbols('x y')
cases=dict(generic=((1,x,y),(x,y)),xzero=((1,0,y),(y,)),yzero=((1,x,0),(x,)),otherzero=((0,1,x),(x,)))
def build(w):
    Q=Matrix.hstack(*Matrix([w]).nullspace()).T*A
    G=Q*B*Q.T
    z=expand(G.det())
    C=Q.T*G.adjugate()*Q
    L=Q*B
    E=[embed(Matrix.eye(9)[:,j],C) for j in range(9)]
    cols=[Matrix(163,1,list(L*M)+[I[j] if j<9 else 0]) for j,M in enumerate(E+SS)]
    target=Matrix(163,1,list(z*L*T0)+[1])
    K=Matrix.hstack(*cols,target).applyfunc(expand)
    return z,K
def run(w,var):
    z,K=build(w)
    D=QQ.frac_field(*var)
    M=DomainMatrix.from_Matrix(K).convert_to(D)
    _,cols=M.rref()
    Mc=M.extract(range(K.rows),list(cols))
    _,rows=Mc.transpose().rref()
    X=Mc.extract(list(rows),range(len(cols)))
    v=X.det();assert v
    d=factor(D.to_sympy(v))
    return dict(normal=list(map(str,w)),detG=str(factor(z)),augmented_rank=len(cols),matrix_rank=len(cols)-int(K.cols-1 in cols),
                rows=list(rows),columns=list(cols),witness_det=str(d))
out={}
for c in a.cases.split(','):
    w,var=cases[c]
    print('start',c,flush=True)
    z=run(w,var);out[c]=z
    print(c,{k:v for k,v in z.items() if k not in ('rows','columns')},flush=True)
    Path(a.out).write_text(json.dumps(out,indent=2))
