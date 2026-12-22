#!/usr/bin/env python3
"""Find and independently replay integral polynomial identities in flattened central exposure minors."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product,combinations,permutations
from math import lcm,gcd
from pathlib import Path
import json
P=Path(__file__).resolve().parent
raw=json.loads((P/'central_universal_affine_result.json').read_text())['coefficients_const_and_6']
ZERO=(0,)*6
def mon(j):return tuple(int(i==j) for i in range(6))
def shift(F,a,c=1):return {tuple(x+y for x,y in zip(k,a)):v*c for k,v in F.items() if v*c}
def plus(A,B,c=1):
 for k,v in B.items():
  x=A.get(k,0)+c*v
  if x:A[k]=x
  elif k in A:del A[k]
def multiply(A,B):
 t={}
 for k,v in B.items():plus(t,shift(A,k,v))
 return t
L=[{k:x for k,x in zip([ZERO,*map(mon,range(6))],v) if x} for v in raw]
diff=[(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))) for p in permutations(range(3))]
def minors(a):
 H=[[{} for _ in range(16)] for _ in range(4)]
 for A,v in zip(product(range(4),repeat=3),L):
  i,j=[b for b in range(3) if b!=a];H[A[a]][4*A[i]+A[j]]=v
 T=[]
 for rows in combinations(range(4),3):
  for cols in combinations(range(16),3):
   f={}
   for t,e in diff:
    x,y,z=[H[rows[j]][cols[t[j]]] for j in range(3)]
    plus(f,multiply(multiply(x,y),z),e)
   if f:T.append((rows,cols,f))
 return T
def maxkey(A):return max(A,key=lambda k:(sum(k),k))
def solve(M,degree,p):
 B={};T=[]
 A=[]
 for j in range(degree+1):
  A.extend(tuple(t.count(k) for k in range(6)) for t in (__import__('itertools').combinations_with_replacement(range(6),j)))
 def push(C,D,c):
  plus(C,D,c)
  if p:
   for j in list(C):
    C[j]%=p
    if not C[j]:del C[j]
 for a in A:
  for i,(_,_,m) in enumerate(M):
   f=shift(m,a);v={};key=(i,a)
   for k in list(f):
    if p:
     f[k]%=p
     if not f[k]:del f[k]
   if not f:continue
   v[key]=1
   while f:
    u=maxkey(f)
    if u==ZERO:
     den=1
     if p:
      g=pow(f[u],-1,p);v={k:x*g%p for k,x in v.items()};wanted=1
     else:
      den=lcm(*(Q(x).denominator for x in v.values()),Q(f[u]).denominator);wanted=int(Q(f[u])*den)
      assert wanted
      v={k:int(Q(x)*den) for k,x in v.items()}
      common=gcd(wanted,*(v.values()))
      if common>1:wanted//=common;v={k:x//common for k,x in v.items()}
     check={}
     for (i,k),x in v.items():push(check,shift(M[i][2],k),x)
     assert check=={ZERO:wanted}
     return {'degree_multiplier':degree,'char':p,'constant':wanted,'steps':[(M[i][0],M[i][1],k,x) for (i,k),x in sorted(v.items())]}
    if u not in B:
     g=pow(f[u],-1,p) if p else Q(1,f[u])
     B[u]=({k:(x*g%p if p else x*g) for k,x in f.items()},{k:(x*g%p if p else x*g) for k,x in v.items()})
     break
    d,w=B[u];z=-f[u];push(f,d,z);push(v,w,z)
 return None
A=[]
for i in range(3):
 M=minors(i)
 q=None
 for d in range(4):
  q=solve(M,d,0)
  if q is not None:break
 print(i,'general-char identity',None if q is None else (q['constant'],q['degree_multiplier'],len(q['steps'])),flush=True)
 V=[q]
 if q:
  s=abs(q['constant']);p=2
  while s>1 and p<=s:
   if s%p==0:
    while s%p==0:s//=p
    t=None
    for d in range(4):
     t=solve(M,d,p)
     if t is not None:break
    print(i,'exceptional char',p,None if t is None else (t['constant'],t['degree_multiplier'],len(t['steps'])),flush=True)
    V.append(t)
   p+=1
 A.append(V)
(P/'central_universal_minors_certificate_result.json').write_text(json.dumps(A,indent=2)+'\n')
