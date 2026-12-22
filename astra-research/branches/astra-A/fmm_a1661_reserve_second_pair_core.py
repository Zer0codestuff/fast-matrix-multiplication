"""Both correction slices vanish on ray: reserve a second independent pair."""
from pathlib import Path
import itertools as it,json
import sympy as sp
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
D=json.loads(Path('FMM-A1650-two-hyperplanes-reserved-core.json').read_text())
R=json.loads(Path('FMM-A1660-double-reserved-rankone-correction-inventory.json').read_text())
out=[]
for d,r in zip(D,R):
 H={(i,j,k):sp.Rational(v)for i,j,k,v in d['tensor']}
 A=[sp.Matrix(7,8,lambda j,k:H.get((i,j,k),0))for i in range(6)]
 B=[sum((f*M for f,M in zip(v,A)),sp.zeros(7,8))for v in r['rankones']]
 F=sp.Matrix(r['rankones']);T=sp.Matrix.hstack(*F.nullspace())
 D0=T.gauss_jordan_solve(sp.Matrix(d['native_ray']).applyfunc(sp.Rational))[0]
 choices=[]
 for ix in it.product(range(2),repeat=2):
  L=sp.eye(7);R=sp.eye(8)
  a=sp.Matrix.hstack(*(B[j].columnspace()[0]for j,i in enumerate(ix)if i==0))if 0 in ix else None
  b=sp.Matrix.vstack(*(B[j].rowspace()[0]for j,i in enumerate(ix)if i==1))if 1 in ix else None
  if a is not None:L=sp.Matrix.hstack(*a.T.nullspace()).T
  if b is not None:R=sp.Matrix.hstack(*b.nullspace())
  W=[L*M*R for M in A]
  assert all(not any(sum((a0*m for a0,m in zip(u,W)),sp.zeros(L.rows,R.cols)))for u in r['rankones'])
  l=sp.Matrix.hstack(*W).columnspace();r0=sp.Matrix.vstack(*W).rowspace()
  X=sp.Matrix.hstack(*l);Y=sp.Matrix.vstack(*r0).T
  Z=[Y.gauss_jordan_solve(X.gauss_jordan_solve(M)[0].T)[0].T for M in W]
  # Recover slices in formal basis T via right inverse of T.T.
  S=T.T.gauss_jordan_solve(sp.eye(T.cols),freevar=True);U=S[0].subs({x:0 for x in S[1]})
  V=[sum((a*m for a,m in zip(u,Z)),sp.zeros(X.cols,Y.cols))for u in U.T.tolist()]
  assert all(M==sum((a*m for a,m in zip(t,V)),sp.zeros(X.cols,Y.cols))for t,M in zip(T.tolist(),Z))
  choices.append(dict(choices=ix,shape=[len(V),X.cols,Y.cols],slices=[fmt(m)for m in V]))
 print(d['h'],d['m'],'d',list(D0),'shapes',[m['shape']for m in choices],flush=True)
 out.append(dict(h=d['h'],m=d['m'],basis=fmt(T),d=fmt(D0),choices=choices))
with Path('FMM-A1661-reserve-second-pair-core.json').open('x')as file:json.dump(out,file)
