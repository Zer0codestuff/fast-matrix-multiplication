#!/usr/bin/env python3
"""Integer row-module certificates for cyclic-contraction modules in the exact rational catalogue."""
from pathlib import Path
import sys,json,math
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import pure
def gcdex(a,b):
 sa=-1 if a<0 else 1;sb=-1 if b<0 else 1
 r,s=abs(a),abs(b);x,u=1,0;y,v=0,1
 while s:
  d=r//s;r,s=s,r-d*s;x,u=u,x-d*u;y,v=v,y-d*v
 return r,sa*x,sb*y

def rowmodule(W,n=16):
 A=[list(a) for a in W];D=[];h=0
 for j in range(n):
  p=next((k for k in range(h,len(A)) if A[k][j]),None)
  if p is None:continue
  A[h],A[p]=A[p],A[h]
  for i in range(h+1,len(A)):
   a,b=A[h][j],A[i][j]
   if not b:continue
   g,s,t=gcdex(a,b);assert s*a+t*b==g>0
   X=A[h];Y=A[i];A[h]=[s*x+t*y for x,y in zip(X,Y,strict=True)];A[i]=[-(b//g)*x+(a//g)*y for x,y in zip(X,Y,strict=True)]
   assert A[h][j]==g and A[i][j]==0
  if A[h][j]<0:A[h]=[-x for x in A[h]]
  for i in range(h):
   q=A[i][j]//A[h][j]
   if q:A[i]=[x-q*y for x,y in zip(A[i],A[h],strict=True)]
  D.append(A[h][j]);h+=1
 if h==n:assert not any(any(a) for a in A[n:])
 return D,A[:h]

O=[]
for n,T in catalog():
 ds=math.lcm(*(Q(v).denominator for t in T for A in t for v in A))
 if ds&(ds-1):continue
 R=[]
 for m in range(3):
  X=[pure(t,m) for t in T];q=math.lcm(*(Q(v).denominator for a in X for v in a));assert not q&(q-1)
  S,B=rowmodule([[int(Q(v)*q) for v in a] for a in X])
  history=[S]
  for step in range(3):
   if len(S)==16 and all(x and not x&(x-1) for x in S):break
   from strassen_nested_robust_cyclic_algebra_utility import mul
   Z=list(B)+[[int(i==j) for i in range(4) for j in range(4)]]+[mul(a,b) for a in B for b in B]
   S,B=rowmodule(Z);history.append(S)
  R.append((q,history,len(S)==16 and all(x and not x&(x-1) for x in S)))
 print(n,'factor denominator',ds,'cyclic algebra module',R,flush=True)
 O.append((n,ds,R))
(P/'strassen_nested_localization_cycle_modules_m0.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
