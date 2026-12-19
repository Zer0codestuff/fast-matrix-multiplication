"""Replays rank≥24 then explores term-exclusive second substitutions."""
from fractions import Fraction as F
import json,sys
from itertools import combinations,product
from pathlib import Path
from flint import nmod_mat,fmpq_mat
from sympy import Matrix
import numpy as np
from E68_even_full_boundary_packets import read,reduce
from koszul_collision_packet_bounds import koszul,P
from math import comb
p=Path(__file__).parent
def run(N,j):
    T,_r,V=reduce(read(N)['boundary',j]);n=len(V)
    T=[tuple(Matrix(q)for q in X)for X in T]
    special=Matrix.hstack(*(T[i][0]for i in range(0,12,3)))
    H=Matrix.hstack(*(v for i in range(0,12,3)for v in T[i][1:]),*(v for X in T[12:] for v in X))
    G=Matrix.hstack(*H.columnspace());assert G.cols==n-4 and Matrix.hstack(G,special).det()
    make=Matrix.hstack(G,special).inv()[:n-4,:]
    U=[[make*V for V in X] for X in T]
    assert Matrix([[u*v for u in U[i][1] for v in U[i][2]] for i in range(0,12,3)]).rank()==4
    E=[U[i][j]for i in range(0,12,3)for j in (1,2)]
    def mod(x):return int(x.p)*pow(int(x.q),-1,P)%P
    ds=[(0,255,85)]
    try:
       for J in json.load(open(p/f'E91-EVEN-BOUNDARY-ASYM-n{N}-i{j}.json')):
          if tuple(J['mask'])not in ds:ds.append(tuple(J['mask']))
    except FileNotFoundError:pass
    for m in ds:
       DD=[]
       for i,mask in enumerate(m):
          A=Matrix.hstack(*(E[k]for k in range(8)if mask&(1<<k)))if mask else Matrix.zeros(11,0)
          B=Matrix.hstack(*A.T.nullspace()).transpose();assert B*A==Matrix.zeros(B.rows,A.cols)
          DD.append(B)
       for X in U[:12]:
          assert any(any(U0) and D*U0==Matrix.zeros(D.rows,1)for D,U0 in zip(DD,X))
       L=[tuple(D*X for D,X in zip(DD,W))for W in U[12:]]
       L=[X for X in L if all(any(v)for v in X)];d=tuple(D.rows for D in DD)
       # Use only constrained stratum full rational tensor; modulo ranks are exact lower certificates.
       S0=Matrix([[w for w in X[0]]for X in L])
       Core=np.zeros(d,dtype=np.int64)
       for X in L:
          W=[[mod(z)for z in v]for v in X]
          Core=(Core+np.multiply.outer(np.multiply.outer(W[0],W[1])%P,W[2])%P)%P
       J=dict(mask=m,shape=d,terms=len(L),spans=[Matrix([[w for w in X[k]]for X in L]).rank() for k in range(3)])
       if m==(0,255,85):
           K=koszul(Core.transpose(1,2,0),3);Z=nmod_mat(K.tolist(),P).rank();assert Z==45
           J['main_rank']=Z
       for k in range(3):
          A=Matrix([[w for w in X[k]]for X in L]);r=A.rank()
          samp=[i for i in range(len(L))if Matrix([list(A[j,:])for j in range(len(L))if j!=i]).rank()<r]
          J[f'single-use-{k}']=samp
       print(J,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
