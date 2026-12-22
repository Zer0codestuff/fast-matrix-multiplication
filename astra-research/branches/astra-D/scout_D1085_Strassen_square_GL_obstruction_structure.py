#!/usr/bin/env python3
"""Exact quadratic obstruction for the two orthogonal conditional hierarchies."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('X=modes')[0]
exec(src)
from flint import fmpq_mat, nmod_mat
from fractions import Fraction
import json

X=modes(B,2)
D=sp.Matrix([[dc(t,z) for z in coord(2)] for t in B]).T
Hbasis=[sp.Matrix([[1,0],[0,0]]),sp.Matrix([[0,1],[0,0]]),sp.Matrix([[0,0],[1,0]])]
cols=[D];tags=[7]*7
pairs=[]
bits=lambda a:1<<a
for m in range(3):
    K=[]
    for H in Hbasis:
        K.append(sp.Matrix([sum(dc(t[:m]+(list(sp.Matrix(M(t[m]))*H),)+t[m+1:],z) for t in B) for z in coord(2)]))
    frac=sp.Matrix.hstack(*K);pairs.append(frac);cols.append(frac);tags+=[bits(m)|bits((m+1)%3)]*3
for m in range(3):
    Y=sp.Matrix.hstack(D,pairs[m],pairs[(m-1)%3])
    ix=[i-Y.cols for i in Y.row_join(X[m]).rref()[1] if i>=Y.cols]
    assert len(ix)==15
    cols.append(X[m][:,ix]);tags+=[bits(m)]*15
W=sp.Matrix.hstack(*cols)
identity=sp.eye(64)
rows=[i-61 for i in W.row_join(identity).rref()[1] if i>=61]
assert len(rows)==3
W=W.row_join(identity[:,rows])
tags+=[0]*3
Wi=W.inv()

# Full GL2/KI physiologic generators independent even in char2.
import numpy as np
from itertools import product
from flint import nmod_mat
Ds=[]
for e,t,H in product(range(3),B[1:],Hbasis):
    n=(e+1)%3
    a=t[:e]+(list(-sp.Matrix(M(t[e]))*H),)+t[e+1:]
    b=t[:n]+(list(H*sp.Matrix(M(t[n]))),)+t[n+1:]
    Ds.append(Wi*sp.Matrix([dc(a,z)+dc(b,z) for z in coord(2)]))
delta=sp.Matrix.hstack(*Ds)
P=1009
A=np.array([[int(sp.numer(x))*pow(int(sp.denom(x)),-1,P)%P for x in l]for l in delta.tolist()],np.int64)
def modm(x):return nmod_mat(*x.shape,(x%P).reshape(-1).tolist(),P)
g=delta.rank();assert g==modm(A).rank()
B=A[:,[int(i)for i in delta.rref()[1]]]
for k in range(1,8):
 v=[i for i in range(64)if (tags[i]&k)!=k]
 print('type',k,'D intersect',g-modm(B[v]).rank())
A0=[]
for k in (1,2,4):
 v=[i for i in range(64)if tags[i]&k==0]
 X,r=modm(B[v]).nullspace()
 A0.append(np.array(X.entries(),np.int64).reshape(g,g)[:,:r])
print('sum of intersections',modm(np.concatenate(A0,axis=1)).rank())
# Determine extra projective lines D modulo triple intersections using mode-pair projections.
import json
O={}
for a in (1,2,4):
 for b in (1,2,4):
  if a==b:continue
  v=[i for i in range(64)if tags[i]==a]
  w=[i for i in range(64)if tags[i]==b]
  O[str((a,b))]=(modm(B[v]).rank(),modm(B[w]).rank())
print(O)
