"""Symbolic exact construction on the rank-ten border of the four cube defect slice."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, Rational, linsolve, cancel, factor_list
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
BB=list(combinations(range(9),2));U=V[11:15,1]
a0,b0,c0=symbols('a b c',nonzero=True)
t=(a0,b0,c0,1/(a0*b0*c0))
eta=a0*c0
p=Matrix([int(i==3) for i in range(9)])
q=Matrix([0,1,-1,0,1,-1,0,1,-1])
r=Matrix([int(i==2) for i in range(9)])
s=Matrix([0,0,0,0,0,0,1,-1,0])
H=p*q.T+q*p.T+eta*(r*s.T+s*r.T)
L=eta*Matrix([[0,0,1,-1,0,1,0,-1,1]])
z=eta*(eta+1)
T=[Matrix(T0[i].tolist())+sum((x*int(u[i])*Matrix(np.outer(u,u).tolist()) for x,u in zip(t,U)),Matrix.zeros(9)) for i in range(9)]
M=[(B*T[i]).row_join(B*H[:,i]).col_join((H[i,:]/eta).row_join(Matrix([[L[i]/eta]]))) for i in range(9)]
N=(B*H).row_join(B*L.T).col_join((L/eta).row_join(Matrix([[z/eta]])))
M.append(N)
J=sum((M[i] for i in (0,4,8)),Matrix.zeros(10));assert J==Matrix.eye(10)
for i,j in combinations(range(10),2):
    K=(M[i]*M[j]-M[j]*M[i]).applyfunc(cancel)
    assert K==Matrix.zeros(10),(i,j,K)
print('unit plus all 45 commutators zero in Q(a,b,c)',flush=True)
X=list(map(int,'1,2,3,4,5,6,7,8,9,10'.split(',')))
V=sum((X[i]*M[i] for i in range(10)),Matrix.zeros(10))
CP=V.charpoly().as_expr()
C=factor(CP)
D=dict(parameters=list(map(str,t)),eta=str(eta),H=[[str(x) for x in r] for r in H.tolist()],
       b=list(map(str,L)),height=str(z),symbolic_commutators_zero=45,unit=True,
       linear_combination=X,charpoly=str(C))
Path(a.out).write_text(json.dumps(D,indent=2));print('charpoly',str(C),flush=True)
