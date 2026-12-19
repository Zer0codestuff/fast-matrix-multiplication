"""Exact curvature invariants and commutative extension on the four single-cube defect slice."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, Rational
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
BB=list(combinations(range(9),2));U=V[11:15,1]
n=9
def curved(A):
 T=[Matrix(A[i].tolist()) for i in range(9)]
 Ks=[T[i]*B*T[j]-T[j]*B*T[i] for i,j in BB]
 R=Matrix([[C[p,q] for p,q in BB] for C in Ks])
 return R,Ks
def frob(A):
 R,Ks=curved(A);r=R.rank()
 I=Matrix.hstack(*Ks)
 # rank on all x,y with rank-two pair basis is not automatically <=2.
 shapes={}
 p=[(i,) for i in range(9)]+list(BB)
 M=[sum((Matrix(A[i].tolist()) for i in j),Matrix.zeros(9)) for j in p]
 for i,j in combinations(range(len(M)),2):
    K=M[i]*B*M[j]-M[j]*B*M[i]
    rr=K.rank()
    if rr>2:
        shapes=dict(x=p[i],y=p[j],rank=rr);break
 return dict(curvature_rank=r,span_image_rank=I.rank(),arbitrary_rank_gt2=shapes)
def tensor(t):
 T=T0.copy()
 for x,u in zip(t,U):T=T+x*np.einsum('i,j,k->ijk',u,u,u)
 return T
data={}
for t in ((0,0,0,0),(1,1,1,1),(1,0,0,0),(0,1,0,0),(1,2,3,4),(-1,-1,-1,-1)):
 data[str(t)]=frob(tensor(t));print(t,data[str(t)],flush=True)
Path(a.out).write_text(json.dumps(data,indent=2))
