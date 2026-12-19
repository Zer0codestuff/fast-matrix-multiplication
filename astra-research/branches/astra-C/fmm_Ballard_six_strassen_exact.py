"""Exact Strassen test and joint pencils for the 5x5x4 candidate."""
from pathlib import Path
from itertools import product
from sympy import Matrix,eye,symbols, factor, Poly, Function
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,random
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
ids=[3,7,9,10,14,18]
V=[Matrix([terms[t][i] for t in ids]).T for i in range(3)]
A,B,C=[v[list(v.T.rref()[1]),:] for v in V]
assert (A.rows,B.rows,C.rows)==(5,5,4)
S=[A*Matrix.diag(*C.row(i))*B.T for i in range(4)]
x=symbols('x:4')
D=sum((w*q for w,q in zip(x,S)),start=eye(5)*0)
fast=Poly(D.det(method='berkowitz'),*x)
assert fast.is_zero
assert A.rank()==B.rank()==5 and C.rank()==4
assert Matrix.vstack(*S).rank()==5 and Matrix.hstack(*S).rank()==5
z=dict(ids=ids,compressed_factor_matrices=[v.tolist() for v in (A,B,C)],slice_matrix=D.tolist(),
       determinant=str(fast.as_expr()),maximal_mode_dimensions=[5,5],
       rank_lower_bound=6)
print(z)
Path(a.out).write_text(json.dumps(z,default=str,indent=2))
