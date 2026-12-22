"""Preserve a square order-seven chart while reducing a rank-two correction to rank one."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat as Mat
p=1009
D=json.loads(Path('FMM-A1663-alternative-first-pair-reservation.json').read_text())
N=json.loads(Path('FMM-A1650-two-hyperplanes-reserved-core.json').read_text())
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def rv(z):return int(z.p)*pow(int(z.q),-1,p)%p
R=[]
for i,(d,n) in enumerate(zip(D,N)):
 rr=random.Random(63154380+i)
 J=next(w for w in d if w['max_square']==7)
 A=[sp.Matrix(M).applyfunc(sp.Rational)for M in J['slices']];assert A[0].shape==(8,7)
 X=[Mat([[rv(z)for z in row]for row in M.tolist()],p)for M in A]
 W=sp.Matrix(n['native_ray']).applyfunc(sp.Rational);assert W.shape==(6,1)
 B=[];span=[]
 for k in range(1,7):
  for I in it.combinations(range(6),k):
   for eps in it.product([-1,1],repeat=k-1):
    f=[0]*6
    for j,e in zip(I,(1,*eps)):f[j]=e
    if sum(a*z for a,z in zip(f,W))!=0:continue
    M=sum((a*x for a,x in zip(f,X)),Mat(8,7,p))
    if M.rank()!=2:continue
    A0=sum((a*x for a,x in zip(f,A)),sp.zeros(8,7)); assert A0.rank()==2
    if sp.Matrix(span+[f]).rank()<=len(span):continue
    cols=A0.columnspace()
    for c in [cols[0],cols[1],cols[0]+cols[1]]:
      P=sp.Matrix.hstack(*c.T.nullspace()).T
      assert (P*A0).rank()==1
      PM=Mat([[rv(z)for z in row]for row in P.tolist()],p)
      fs=[[rr.randint(-2,2)for _ in range(6)]for _ in range(5)]
      if not any((PM*sum((a*x for a,x in zip(g,X)),Mat(8,7,p))).det()for g in fs):continue
      B.append(dict(phi=f,kill=fmt(c),projection=fmt(P),slices=[fmt(P*M)for M in A]))
      span.append(f);break
    if len(span)>=5:break
   if len(span)>=5:break
  if len(span)>=5:break
 print(i,J['h'],J['m'],'viable rank-two correction patches',len(span),span,flush=True)
 R.append(dict(i=i,h=J['h'],m=J['m'],choice=J['choice'],d=n['native_ray'],corrections=B,span=len(span)))
with Path('FMM-A1664-ranktwo-correction-kill-to-one.json').open('x')as file:json.dump(R,file)
