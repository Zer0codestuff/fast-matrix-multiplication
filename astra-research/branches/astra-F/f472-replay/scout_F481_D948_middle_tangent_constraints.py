"""Linear tangent filtering for generic six-palette rank16 under named frozen directions."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import sys,json,numpy as np
from flint import nmod_mat as M
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
p0=H['p0'];B=H['BQ'];J=H['J'];K=H['K'];T=H['X'];mod=H['mod'];L=H['L0'];t=(Q(-1),)*6
A=[]
for s in (2,3):
 q=tuple(x+(i==s)*p0 for i,x in enumerate(t))
 D=H['target'](q,H['H']['P0'])
 G,_=H['maps'](q)
 F=H['native'](B,G)
 rhs=[mod((x-y)/p0)for x,y in zip(D,H['coeff'](B))]+[-mod(x/p0)for x in H['minors'](F)]
 dl=[[[mod((x-y)/p0)for x,y in zip(a,b)]for a,b in zip(u,v)]for u,v in zip(G,L)]
 t0=H['native'](B,dl)
 A.append((rhs,t0))
def mv(A,B):
 X=np.array(A,dtype=np.int64);Y=np.array(B,dtype=np.int64);return X@Y%p0
def fix(a,b,selected):
 T0=[];R=[]
 for i in selected:
  n=[mod(x)for x in T[i][a]]
  if b=='projective':
   j=next(j for j in range(16)if n[j])
   N=[[int(k==j0)*n[j]-int(k==j)*n[j0] for k in range(16)]for j0 in range(16)if j0!=j]
  else:
   Q0=np.array(n,dtype=np.int64).reshape(4,4)
   if b=='colspace':Q0=Q0.T
   V,d=M(Q0.tolist(),p0).nullspace()
   assert d==2
   vv=np.array(V.tolist(),dtype=np.int64)[:,:d].T
   if b=='colspace':N=[[int(k1==j0)*v[k0]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
   else:N=[[int(k0==j0)*v[k1]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
  np0=mv(N,[[mod(x)for x in W]for W in L[a]])
  for h,row in enumerate(np0):
   T0.append([int(row[k])if i==j and a==b else 0 for j,b,k in J])
  R.extend([[-int(x) for x in mv(N,[mod(x)for x in t0[i][a]])]for rhs,t0 in A] and list(map(list,zip(*[[-int(x) for x in mv(N,[mod(x)for x in t0[i][a]])]for rhs,t0 in A]))))
 return T0,R
def audit(F):
 Q=list(K.tolist());R=list(map(list,zip(*[a for a,t0 in A])))
 for a,b,sel in F:
  q,r=fix(a,b,sel);Q+=q;R+=r
 r=M(Q,p0).rank()
 H=[]
 for j in range(2):
  H.append(M([v+[w[j]%p0] for v,w in zip(Q,R)],p0).rank())
 H.append(M([v+[sum(w)%p0] for v,w in zip(Q,R)],p0).rank())
 return r,H
U=tuple(range(16));D=[(0,'colspace',U),(1,'rowspace',U),(2,'projective',U)]
for n in range(4):
 for W in combinations(D,n):
  print([(a,b)for a,b,_ in W],audit(W),flush=True)
for a,b,U in D:
 print('single',a,b,[(i,audit([(a,b,[i])]))for i in U],flush=True)
