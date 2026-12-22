#!/usr/bin/env python3
"""Independent full Brent replay of null-cohort rank subtraction on 3^3 seed square."""
from scout_D811_null_physical_product_verified_native_catalog import load
from fractions import Fraction as Q
import numpy as np
from itertools import product
from pathlib import Path
from math import lcm
import json
from sympy import Matrix,eye,zeros

seed=json.load(open('../../../.local/ref/renew/solven.json'))['schemes'][6839]
D,T0=load(seed)
assert D==(3,3,3) and len(T0)==24
# Cyclically rotate, so the sole null pair B*C becomes the physical first edge.
T=[tuple(Matrix(3,3,lambda i,j: row[mode].get((i,j),0)) for mode in (1,2,0)) for row in T0]
A,B,C=T[0];assert A*B==zeros(3) and any(A) and any(B) and any(C)
K=Matrix.hstack(*B.columnspace())
J=Matrix.hstack(*K.T.nullspace())
M=K.row_join(J)
assert M.det()!=0
P=M*Matrix.diag(*([1]*K.cols+[0]*J.cols))*M.inv()
assert P*P==P and P*B==B and A*P==zeros(3)
def kr(A,B):return Matrix(A.rows*B.rows,A.cols*B.cols,lambda i,j:A[i//B.rows,j//B.cols]*B[i%B.rows,j%B.cols])
P1=kr(P,eye(3));P2=kr(eye(3),P)
G=eye(9)-P2/2;Gi=eye(9)+P2
H=eye(9)-P1/2;Hi=eye(9)+P1
assert G*Gi==H*Hi==eye(9)
Ts=[]
killed=[]
for i,j in product(range(len(T)),repeat=2):
 A,B,C=(kr(a,b) for a,b in zip(T[i],T[j]))
 if i==j==0:
  assert A*Gi==A*Hi==A
  assert (G+H-eye(9))*B==zeros(9)
  killed.append([i,j]);continue
 if i==0:A,B=A*Gi,G*B
 if j==0:A,B=A*Hi,H*B
 assert all(any(M) for M in (A,B,C))
 Ts.append((A,B,C))
den=[lcm(*(int(v.q) for row in Ts for v in row[x])) for x in range(3)]
nt=len(Ts);d=81
f=[np.array([[int(v*den[x]) for v in row[x]]for row in Ts],dtype='int64') for x in range(3)]
bound=nt
for g in f:bound*=int(np.abs(g).max())
assert bound<2**63 and np.prod(np.array(den,dtype=object))<2**63
U=(f[0][:,:,None]*f[1][:,None,:]).reshape(nt,d*d)
T=(U.T@f[2]).reshape((d,d,d))
E=np.zeros((d,d,d),dtype='int64')
for i,j,k in product(range(9),repeat=3):E[i*9+j,j*9+k,k*9+i]=den[0]*den[1]*den[2]
assert np.array_equal(T,E)
o=dict(seed=seed['file'],seed_reverified_num_terms=24,seed_shape=D,null_term_cyclic_rotation=0,
       plain_product_terms=24**2,modified_terms=nt,killed=killed,Brent_coefficients=d**3,coefficients_wrong=0,
       coefficient_denominators=den,int64_bound=bound,comparison_stronger_known_same_shape=486,
       scope='Only local rank savings against a fixed product; dominated by the existing catalog.')
Path('verify-D813-exact-null-cohort-fusion.json').write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(o))
