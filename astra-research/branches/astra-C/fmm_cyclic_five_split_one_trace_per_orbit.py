"""Linear necessary condition for a paired split with only one active factor per orbit."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix, Rational
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--box',type=int,default=1)
a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=Matrix(np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2]).reshape(9,81).tolist())
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
I=Matrix([[int(i in (0,4,8)) for i in range(9)]])
def cubic(v):
 return Matrix(sum(np.einsum('i,j,k->ijk',*q) for q in set(permutations(tuple(map(tuple,v))))).reshape(9,81).tolist())
SS=[cubic([V[11+k][j] for j in c]) for k in range(4) for c in combinations_with_replacement(range(3),3)]
def embed(x,C):
 T=[]
 for i,j,k in product(range(9),repeat=3):
    T.append(x[i]*C[j,k]+x[j]*C[i,k]+x[k]*C[i,j])
 return Matrix(9,81,T)
out={}
for i in [0]:
 A=Matrix(V[11+i].tolist())
 seen=set()
 for w in product(range(-a.box,a.box+1),repeat=3):
    if not any(w):continue
    D=Matrix([w]);d=next(x for x in w if x)
    key=tuple(Rational(x,d) for x in w)
    if key in seen:continue
    seen.add(key)
    Q=Matrix.hstack(*D.nullspace()).T*A
    G=Q*B*Q.T
    z=dict(normal=list(map(str,key)),nondegenerate=bool(G.det()))
    if G.det():
        C=Q.T*G.inv()*Q
        assert Q*B*C==Q
        L=Q*B
        E=[embed(Matrix.eye(9)[:,j],C) for j in range(9)]
        cols=[Matrix(163,1,list(L*M)+[I[j] if j<9 else 0]) for j,M in enumerate(E+SS)]
        target=Matrix(163,1,list(L*T0)+[1])
        K=Matrix.hstack(*cols)
        r=K.rank();s=K.row_join(target).rank()
        z.update(matrix_rank=r,augmented_rank=s,possible=(r==s))
    out[str(key)]=z
    print(z,flush=True)
    Path(a.out).write_text(json.dumps(out,indent=2))
