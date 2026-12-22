"""Recompute all four legal first-pair reservations, seeking a stronger square chart."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
H=exact();rr=random.Random(631)
D=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
R=[]
for J in D:
 h,m=J['h'],J['mode'];other=3-h-m;ax=[m,h,other]
 M=[sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
 W=sp.Matrix(J['forms']);Z=[sum((a*m for a,m in zip(u,M)),sp.zeros(9,8))for u in W.tolist()]
 assert all(A.rank()==1 for A in Z)
 E=sp.Matrix.hstack(*W.nullspace());X=E.T.gauss_jordan_solve(sp.eye(6),freevar=True);T=X[0].subs({x:0 for x in X[1]}).T
 out=[]
 for I in it.product(range(2),repeat=2):
    a=sp.Matrix.hstack(*(Z[j].columnspace()[0]for j,i in enumerate(I)if i==0))if 0 in I else None
    b=sp.Matrix.vstack(*(Z[j].rowspace()[0]for j,i in enumerate(I)if i==1))if 1 in I else None
    P=sp.Matrix.hstack(*a.T.nullspace()).T if a is not None else sp.eye(9)
    Q=sp.Matrix.hstack(*b.nullspace())if b is not None else sp.eye(8)
    A=[P*m*Q for m in M]
    assert all(not any(sum((a0*m for a0,m in zip(u,A)),sp.zeros(P.rows,Q.cols)))for u in W.tolist())
    B=[sum((a0*m for a0,m in zip(u,A)),sp.zeros(P.rows,Q.cols))for u in T.tolist()]
    assert all(m==sum((u*z for u,z in zip(e,B)),sp.zeros(P.rows,Q.cols))for m,e in zip(A,E.tolist()))
    l=sp.Matrix.hstack(*B).rank();r=sp.Matrix.vstack(*B).rank()
    n=max(sum((rr.randint(-2,2)*Z0 for Z0 in B),sp.zeros(P.rows,Q.cols)).rank()for _ in range(16))
    out.append(dict(h=h,m=m,choice=I,slices=[fmt(m)for m in B],phi_space=fmt(E),effective=[l,r],max_square=n))
 print(h,m,[(a['choice'],a['effective'],a['max_square'])for a in out],flush=True);R.append(out)
with Path('FMM-A1663-alternative-first-pair-reservation.json').open('x')as file:json.dump(R,file)
