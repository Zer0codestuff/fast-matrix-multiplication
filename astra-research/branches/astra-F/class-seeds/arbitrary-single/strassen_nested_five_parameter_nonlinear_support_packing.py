#!/usr/bin/env python3
"""Prove a uniform fractionality count by rederiving parity contradictions on surviving slot sets."""
from pathlib import Path
from itertools import combinations_with_replacement
from functools import lru_cache
import sys,json,time
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
ctx=S['ctx'];fmpq=S['fmpq'];den2=S['den2'];num=S['num'];v2=S['v2'];at0=S['at0'];origin=S['origin']
s,t,u,w,v=ctx.gens()
zz=fmpq(0)
rows=[];terms=[];fracs=[];B={}
def pack(N):
 q=at0(N)/origin;D=(N-q*den2).to_dict()
 return q,D
def addpoly(a,b,t):
 for u,v in b.items():
  r=a.get(u,zz)+t*v
  if r:a[u]=r
  elif u in a:del a[u]
for i,j in combinations_with_replacement(range(48),2):
 for h in range(8) if i!=j else ('single',*range(8)):
  N=num(i,j,h)
  if not N:continue
  q,W=pack(N)
  terms.append((i,j,h));fracs.append((q,W))
  Y=W.copy()
  for p,A in B.items():
   if p in Y:addpoly(Y,A,-Y[p]/A[p])
  if Y:
   pos=max(Y);B[pos]=Y
piv=list(B);assert len(piv)==24
cols=piv+[None]
for q,W in fracs:rows.append(tuple(W.get(c,zz) if c is not None else q for c in cols))
targets=[];names=[]
for nm,x in zip('stuw',(8*s,8*t,8*u,8*w)):
 for sg in (-1,1):
  T=den2*(1+sg*x)/2
  targets.append(T);names.append((nm,sg))
 T=((-4*x)*den2)//(x*x-1)
 assert T*(x*x-1)==(-4*x)*den2
 targets.append(T);names.append((nm,0))
fixed=[]
for N in targets:
 q,W=pack(N);Z=W.copy()
 for p,A in B.items():
  if p in Z:addpoly(Z,A,-Z[p]/A[p])
 assert not Z
 fixed.append(tuple(W.get(c,zz) if c is not None else q for c in cols))
# The same polynomial may have different term supports. Store all, and favor
# small-support pivots and lower size coefficients in the certificate rows.
support=[(1<<i)|(1<<j) for i,j,h in terms]
print('available contractions',len(rows),'compact multivariate dimensions',len(cols),'targets',len(targets),flush=True)
def add(a,b,t):
 X=a.copy()
 for u,v in b.items():
  z=X.get(u,zz)+t*v
  if z:X[u]=z
  elif u in X:del X[u]
 return X
def union(a):
 z=0
 for i in a:z|=support[i]
 return z
def pivot_for(D):
 R={i:(a,{i:fmpq(1)}) for i,a in enumerate(rows) if not support[i]&D}
 O=[]
 for j in range(len(cols)):
  C=[(v2(a[j]),len({i for i in Q}),union(Q).bit_count(),i) for i,(a,Q) in R.items() if a[j]]
  if not C:continue
  _,_,_,i=min(C);a,P0=R.pop(i)
  O.append((j,a,P0))
  for k,(b,R0) in list(R.items()):
   if not b[j]:continue
   e=b[j]/a[j];assert v2(e)>=0
   T=b[:j]+tuple(x-e*y for x,y in zip(b[j:],a[j:]))
   assert not T[j]
   R[k]=(T,add(R0,P0,-e))
 return O
def test(X,O):
 R={}
 for j,a,Q in O:
  if not X[j]:continue
  c=X[j]/a[j]
  if v2(c)<0:return None
  X=X[:j]+tuple(x-c*y for x,y in zip(X[j:],a[j:]))
  R=add(R,Q,c)
 return R if not any(X) else None
@lru_cache(None)
def cert(D):
 O=pivot_for(D)
 W=[test(X,O) for X in fixed]
 H=[]
 for j in range(0,len(W),3):
  if W[j+2] is None:continue
  for k in (j,j+1):
   if W[k] is None:continue
   a,b=W[k],W[j+2];J=union(a)|union(b)
   H.append((J.bit_count(),len(a)+len(b),J,k,j+2,a,b))
 if not H:return None
 _,_,J,k,j,a,b=min(H,key=lambda f:f[:5])
 assert not J&D and all(v2(c)>=0 for c in list(a.values())+list(b.values()))
 return J,k,j,a,b
proof={}
def label(a):
 return [(*terms[i],str(c)) for i,c in sorted(a.items())]
def direct(B0,depth):
 if B0 not in proof:proof[B0]=cert(B0)
 C=proof[B0]
 if C is None:return False,B0
 if depth==0:return True,B0
 J=C[0]
 for i in range(48):
  if J>>i&1:
   ans,why=direct(B0|1<<i,depth-1)
   if not ans:return ans,why
 return True,B0
M=int(sys.argv[1]) if len(sys.argv)>1 else 2
best=0
for k in range(M+1):
 a,D=direct(0,k)
 print('depth',k,'proved',a,'visited subsets',len(proof),'first uncovered',tuple(i for i in range(48) if D>>i&1),flush=True)
 if not a:break
 best=k+1
J=[]
for D,R in sorted(proof.items()):
 if not R:continue
 mask,a,b,A,B0=R
 for i,U in ((a,A),(b,B0)):
  assert sum((c*num(*terms[j]) for j,c in U.items()),S['zz'])==targets[i]
 J.append({'assumed_bad':D,'support':mask,'target_names':[names[a],names[b]],'proof_contractions':[label(A),label(B0)]})
(P/'strassen_nested_five_parameter_nonlinear_support_packing_m0.json').write_text(json.dumps({'proved_lower_fractionality':best,'nodes':len(proof),'certificates':J},indent=1)+chr(10))
