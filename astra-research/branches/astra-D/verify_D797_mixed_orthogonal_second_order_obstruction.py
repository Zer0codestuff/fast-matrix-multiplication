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

H=sp.Matrix([[-1,-2],[2,1]])
assert H.T*sp.Matrix([[2,1],[1,2]])+sp.Matrix([[2,1],[1,2]])*H==sp.zeros(2)
Ds=[]
for e,t in product(range(3),B[1:]):
    n=(e+1)%3
    a=t[:e]+(list(-sp.Matrix(M(t[e]))*H),)+t[e+1:]
    b=t[:n]+(list(H*sp.Matrix(M(t[n]))),)+t[n+1:]
    Ds.append(Wi*sp.Matrix([dc(a,z)+dc(b,z) for z in coord(2)]))
FQ=[(i,j) for i,j in product(range(64),repeat=2) if tags[i]&tags[j]==0]
delta=sp.Matrix.hstack(*Ds)
assert delta.rank()==17
kk=delta.nullspace()
assert len(kk)==1 and kk[0]==sp.ones(18,1)
G=[]
for aa,bb in product(range(18),repeat=2):
    a,i=divmod(aa,6);b,j=divmod(bb,6)
    u=Ds[6*b+i];v=Ds[6*a+j]
    G.append([u[p]*v[q] for p,q in FQ])
MM=fmpq_mat([[str(z) for z in x] for x in zip(*G)])
rank=MM.rank()
assert rank==17**2
print('obstruction rank',rank,'of',MM.ncols(),'rows',MM.nrows())
rr={}
for a,b in product(range(3),repeat=2):
    ids=[u*18+v for u,v in product(range(a*6,a*6+6),range(b*6,b*6+6))]
    B0=fmpq_mat([[MM[i,j] for j in ids] for i in range(MM.nrows())])
    rr[a,b]=B0.rank()
print('single block ranks',rr)
assert all(v==36 for v in rr.values())
# Store row basis for subsequent exact bilinear checks. If RREF in flint, take leading rank rows.
A,_=MM.rref()
small=[[str(A[i,j]) for j in range(A.ncols())] for i in range(rank)]
report=dict(delta_rank=17,delta_kernel=[1]*18,obstruction_rank=rank,domain=324,codomain_quotient=len(FQ),
            kernel_dim=324-rank,single_edge_blocks={str(k):v for k,v in rr.items()},
            row_basis_constraints=small)
Path('verify-D797-mixed-orthogonal-second-order-obstruction.json').write_text(json.dumps(report,indent=2)+'\n')
