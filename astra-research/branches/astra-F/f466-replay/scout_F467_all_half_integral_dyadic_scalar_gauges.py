"""Enumerate stable lattices of the doubled cyclic contraction orders at all possible dyadic depth-one parameters."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import lcm,prod,gcd
from hashlib import sha256
from collections import Counter,deque
import json, numpy as np
from sympy import Matrix, Rational
from sympy.matrices.normalforms import hermite_normal_form
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
L=json.loads((p.parent/'f446-replay'/'verify_F450_all_half_integral_physical_gauges.json').read_text())['lattices']
I=Matrix.eye(4)
class Pending(Exception):pass
def at(t,v):
 e,L=v
 return sum(c*prod(t[i]**j for i,j in enumerate(g))for g,c in L)/prod(x**j for x,j in zip([q for u in t for q in (u,u-1)],e))
def sym(x):return Rational(x.numerator,x.denominator)
def v2(v):
 if not v:return 10000
 a,b=abs(int(v.p)),int(v.q)
 return (a&-a).bit_length()-(b&-b).bit_length()
def trace(x):return sum(x[i,i]for i in range(4))
def enc(A):return [str(x)for x in A]
def norm(C):
 C=Matrix(C)
 a=lcm(*(int(v.q)for v in C));C=C*a
 g=gcd(*(int(v)for v in C));g&=-g
 return hermite_normal_form(Matrix(C.rows,C.cols,[int(x/g)for x in C]))
def canon_work(C):
 a=lcm(*(int(v.q)for v in C));assert a&(a-1)==0
 return hermite_normal_form(Matrix(C.rows,C.cols,[int(x*a)for x in C]))/a
def mask(v):
 return sum((int(q)%2)<<i for i,q in enumerate(v))
def add(S,u):return S|{v^u for v in S}
P0=[]
for q in L:
 if len(q['W'])==4:continue
 V={0}
 for v in q['W']:V=add(V,mask(map(int,v)))
 P0.append((V,Matrix(q['lift'])*Matrix.diag(*(2**e for e in q['e']))))
def act(A,v):
 return sum((sum(int(A[i,j])*((v>>j)&1)for j in range(4))%2)<<i for i in range(4))
def neighbors(A):
 B0=I
 for k in range(16):
  M0=canon_work(Matrix.hstack(B0,*(b*B0 for b in A)))
  if M0==B0:break
  B0=M0
 else:raise Pending('initial lattice growth')
 seen=set();Z=[];q=deque([norm(B0)])
 while q:
  B=q.popleft();x=tuple(B)
  if x in seen:continue
  if len(seen)>=4000:raise Pending('too many lattice classes')
  seen.add(x);J=B.inv()
  G=[J*b*B for b in A]
  assert all(v2(v)>=0 for b in G for v in b)
  Z.append(B)
  M=[Matrix(4,4,[int(v.p)%2 for v in g])for g in G]
  tab=[set(act(A,u)for A in M)for u in range(16)]
  for W,L in P0:
   if not all(tab[u] <= W for u in W):continue
   F=norm(B*L)
   if tuple(F)not in seen:q.append(F)
 return Z
items=[]
T=[Q(-1),Q(1,2),Q(2)]
U=[Q(s)*Q(2)**e for e in [0,-1,1,-2,2]for s in(1,-1)]
for t in product(T,U,T):
 A=[[Matrix(4,4,[sym(at(t,v))for v in a])for a in s]for s in D]
 E=[[2*s[a]*s[(a+1)%3]*s[(a+2)%3]for s in A]for a in range(3)]
 Pstar=None
 for a in range(3):
  B=E[a]
  bad=next(((i,j,str(trace(q*r)))for i,q in enumerate(B)for j,r in enumerate(B[:i+1])if v2(trace(q*r))<0),None)
  if bad is not None:Pstar=(a,bad);break
 if Pstar is not None:
  print(t,'no stable lattice by trace',Pstar,flush=True)
  items.append(dict(t=list(map(str,t)),bad_trace=Pstar));continue
 try:L0=[neighbors(X)for X in E]
 except Pending as f:
  print(t,'unresolved',str(f),flush=True);items.append(dict(t=list(map(str,t)),unresolved=str(f)));continue
 print(t,'stable vertex lattice counts',list(map(len,L0)),flush=True)
 # Exact vectorized valuation computation for all pairs of lattice gauges.
 def integer_slots(S):
  E=[lcm(*(int(x.q)for x in q))for q in S]
  F=[[int(x*d)for x in q]for q,d in zip(S,E)]
  assert all(q&(q-1)==0 for q in E)
  return np.array(F,dtype=np.int64).reshape(len(S),4,4),np.array([q.bit_length()-1 for q in E])
 HH=[integer_slots(q)for q in L0]
 II=[integer_slots([q.inv()for q in z])for z in L0]
 def valpairs(a):
  J,j=II[a];H,h=HH[(a+1)%3];U,u=integer_slots([s[a]for s in A])
  assert int(abs(J).max())*int(abs(H).max())*int(abs(U).max())*16<2**62
  B=np.einsum('aih,shw,bwk->absik',J,U,H)
  P=abs(B);Q0=np.zeros_like(P)
  mask=P!=0
  while np.any(mask & ((P&1)==0)):
   live=mask&((P&1)==0);P[live]>>=1;Q0[live]+=1
  Q0[~mask]=1000
  return Q0.min(axis=(3,4))-j[:,None,None]-h[None,:,None]-u[None,None,:]
 Vdet=[valpairs(a)for a in range(3)]
 w=[]
 for i,j in product(range(len(L0[0])),range(len(L0[1]))):
  E0=Vdet[0][i,j]+Vdet[1][j,:]+Vdet[2][:,i]
  for k in np.flatnonzero(E0.min(axis=1)>=-1):
   w.append(([i,j,int(k)],Counter(map(int,E0[k]))))
 print(t,'half-integral orbit lattice class count',len(w),w[:3],flush=True)
 items.append(dict(t=list(map(str,t)),lattice_counts=list(map(len,L0)),half_integral=w,vertex_lattices=[[enc(v)for v in a]for a in L0]))
(p/'scout_F467_all_half_integral_dyadic_scalar_gauges.json').write_text(json.dumps(items,indent=2)+'\n')
