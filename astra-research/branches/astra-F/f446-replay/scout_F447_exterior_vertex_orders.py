"""Palette algebra and lattice constraints for physical gauges of the native length-16 core."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod
from collections import Counter
import json
from flint import fmpq as F,fmpq_mat as M
p=Path(__file__).parent
D=json.loads((p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_text())['slot_factors']
def val(a,t):
 e,M=a
 return Q(sum(v*prod(x**n for x,n in zip(t,g))for g,v in M),
          prod(x**n for x,n in zip([q for u in t for q in (u,u-1)],e)))
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def mod(x,m):
 q=Q(x);return q.numerator*pow(q.denominator,-1,m)%m
def rank(A):
 D={}
 for x in A:
  x=list(x)
  for j in range(len(x)):
   v=x[j]
   if not v:continue
   if j in D:x=[a-v*b for a,b in zip(x,D[j])]
   else:D[j]=[a/v for a in x];break
 return len(D)
def bw(X,i,j):
 u=0
 for h in range(4):u^=((X>>(4*i+h))&1)*((j>>h)&1)
 return u
def action(X,v):return sum(bw(X,i,v)<<i for i in range(4))
def closure(A):
 M={0}
 for a in A:
  if a not in M:M|={a^x for x in M}
 return M
S={tuple(sorted(closure(r)))for k in range(4)for r in __import__('itertools').combinations(range(1,16),k)}
J=[]
for t in [(-1,-1,-1),(-1,1,-1),(3,1,3),(5,1,5),(3,1,5),(-1,3,-1),(5,3,7)]:
 R=[[[val(a,t)for a in x]for x in r]for r in D[:32]]
 V=[]
 for a in range(3):
  b,c=(a+1)%3,(a+2)%3
  A=[mat(s[a],mat(s[b],s[c]))for s in R]
  assert all(sum(x[i]for i in range(0,16,5))==1 for x in A)
  Z=[sum(mod(v,2)<<i for i,v in enumerate(x))for x in A]
  W=[s for s in S if len(s)>1 and all(action(u,v)in s for u,v in product(Z,s))]
  basis=[A[0]]
  gen=A+[list(Q(i%5==0)for i in range(16))]
  E={}
  def add(x):
   x=list(x)
   for j in range(16):
    v=x[j]
    if not v:continue
    if j in E:x=[a-v*b for a,b in zip(x,E[j])]
    else:E[j]=[a/v for a in x];return True
   return False
  V0=[]
  for x in gen:
   if add(x):V0.append(x)
  for x in V0:
   for y in gen:
    z=mat(x,y)
    if add(z):V0.append(z)
  N={0};B=[]
  def add2(x):
   if x not in N:N.update({x^v for v in N});return True
   return False
  def mul2(X,Y):
   return sum((sum(((X>>(4*i+k))&1)*((Y>>(4*k+j))&1)for k in range(4))%2)<<(4*i+j)for i,j in product(range(4),repeat=2))
  for x in Z+[0x8421]:
   if add2(x):B.append(x)
  for x in B:
   for y in Z:
    z=mul2(x,y)
    if add2(z):B.append(z)
  print(t,a,'Qalg',len(E),'F2alg',len(B),'submodule dims',Counter(len(s).bit_length()-1 for s in W),flush=True)
  V.append(dict(a=a,q_algebra_rank=len(E),binary_order_rank=len(B),nonzero_proper_binary_subspaces=W))
 J.append(dict(t=t,V=V))
(p/'scout_F447_exterior_vertex_orders.json').write_text(json.dumps(J,indent=2)+'\n')
