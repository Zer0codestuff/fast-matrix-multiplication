"""Possible one-dimensional orthogonal factors of any tetrahedral cubic residual."""
from itertools import product,combinations_with_replacement
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, groebner, solve
from fmm_ballard_c4_involution import base
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int);P.add_argument('--ann-slot',type=int)
a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=Matrix(np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2]).reshape(9,81).tolist())
B=Matrix(np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()].tolist())
U=V[11:15]
Y=list(combinations_with_replacement(range(9),2))
def v(A):return Matrix([A[i,j] for i,j in Y])
def sym(u,w):return u*w.T+w*u.T
def cube2(U):
 M=[Matrix(u.tolist()) for u in U]
 return [v(sym(M[i],M[j])) for i,j in combinations_with_replacement(range(3),2)]
SS=Matrix.hstack(*(q for o in U for q in cube2(o)))
Q=Matrix.hstack(*SS.T.nullspace()).T
x=symbols('x:8')
f=Matrix([*x,1-x[0]-x[4]])
M=Matrix(9,9,list((B*f).T*T0))
G=[expand(z) for z in Q*v(f*f.T-M)]
if a.ann_slot is not None:G += list(Matrix(U[a.ann_slot].tolist())*B*f)
I=groebner(G,*x,order='grevlex',domain=(QQ if a.prime is None else None),modulus=a.prime)
D=dict(number_of_polynomials=len(G),groebner=[str(z.as_expr()) for z in I.polys],zero_dimensional=I.is_zero_dimensional)
print(D,flush=True)
if I.is_zero_dimensional and a.prime is None:
 J=I.fglm('lex')
 D['lex']=[str(z.as_expr()) for z in J.polys]
 try:
    R=solve([z.as_expr() for z in J.polys],x,dict=True)
    D['solutions']=[[str(f0.subs(r)) for f0 in f] for r in R if len(r)==8]
 except Exception as e:
    D['err']=repr(e)
Path(a.out).write_text(json.dumps(D,indent=2))
