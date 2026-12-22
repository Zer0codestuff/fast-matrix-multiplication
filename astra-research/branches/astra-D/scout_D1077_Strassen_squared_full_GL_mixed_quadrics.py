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
G=[(s,t)for s,t in product(range(64),repeat=2)if not tags[s]&tags[t]]
Ai,Aj=[np.array(s) for s in zip(*G)]
F=(A[Ai,:,None]*A[Aj,None,:]).reshape(len(G),54*54)%P
r=modm(F).rank()
print('delta rank',g,'image dims per modes', [g-modm(A[[i for i in range(64)if not tags[i]&(1<<a)]]).rank()for a in range(3)],'projected D square rank',r,'kernel',g*g-r,flush=True)
