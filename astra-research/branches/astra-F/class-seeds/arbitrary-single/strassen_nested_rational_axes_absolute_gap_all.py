#!/usr/bin/env python3
"""Symbolic 2-adic chart coverage of the lattice gap along verified DPS201 axes."""
from pathlib import Path
import sys,json,math
from functools import lru_cache
from fractions import Fraction as F
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from residual_public_rank16_verify_rational_curves import trim,mul,gcd,quo
from residual_public_rank16_ambient_support import ambient_curve
from residual_public_rank16_two_step import decode
from residual_public_rank16_dyadic_curves import reciprocal,range_P,v2
from residual_public_rank16_dyadic_isotopy_axes import times,poly_term
from fractional_term_graph import PATTERNS
K=P.parent.parent/'rank48-public';n='4x4x4_48_201'
R=json.load(open(K/(n+'_residual_8cube.json')));fixed=R['frozen_ids'];var=R['residual_ids'];Q=json.load(open(P/'strassen_nested_robust_fractionality_gap_multileg_m0.json'))
S=json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'));_,ids,S0=next(q for q in S if q[0]==n);assert set(ids)==set(fixed)
M=json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'));_,_,_,_,B,E=next(q for q in M if q[0]==n)
X=json.load(open(P/'strassen_nested_middle_leg_open_contractions_m0.json'));_,_,_,_,J=next(q for q in X if q[0]==n)
assert len(E)==320 and len(J)==128
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets
# Frozen terms determine these cyclic subspace charts; zero placeholders are never queried.
W0=[None]*48
for i,t in zip(fixed,R['frozen_tensor_factorization'],strict=True):W0[i]=[[F(v) for v in x] for x in t]
U=[[sum(1<<j for j in v) for u,v in stable_subsets(W0,fixed,m)] for m in range(3)]
roots={}
for f in (n+'_public_rank16_verified_rational_curves_20_reparam.json',n+'_public_rank16_verified_rational_curves_20.json'):
 for z in json.load(open(K/f)):roots.setdefault(tuple(z['direction']),z)

def rat(a,b):
 if not a:return (), (F(1),)
 g=gcd(a,b);return quo(a,g),quo(b,g)

def contractions(z):
 T=[None]*48
 for i,t in zip(fixed,R['frozen_tensor_factorization'],strict=True):T[i]=((F(1),),[tuple(trim([F(v)]) for v in r) for r in t])
 Y=ambient_curve(decode(z['curves']),R['ambient_integer_embeddings']);assert len(Y)==16
 for i,t in zip(var,Y,strict=True):
  d,W1=poly_term(t);T[i]=(d,[tuple(M) for M in W1])
 @lru_cache(None)
 def matrix(seq):
  t=T[seq[0][1]][1][seq[0][0]]
  for m,i in seq[1:]:t=tuple(times(t,T[i][1][m]))
  return t
 @lru_cache(None)
 def trace(seq):
  X=matrix(seq);p=[]
  from residual_public_rank16_verify_rational_curves import add
  t=()
  for j in range(4):t=add(t,X[5*j])
  return t
 def parts(i,j,h):
  assert type(h) is int
  return [tuple((m,(i,j)[k]) for m,k in l) for l in PATTERNS[h]]
 def scalar(e):
  i,j,q,h=e
  if h=='single':v=rat(trace(((0,i),(1,i),(2,i))),T[i][0]);assert v[0][0]/v[1][0]==F(q);return v
  L=parts(i,j,h);Z=(F(1),)
  for u in L:Z=mul(Z,trace(u))
  v=rat(Z,mul(T[i][0],T[j][0]));assert v[0][0]/v[1][0]==F(q),(e,v);return v
 def open01(e):
  i,j,h,c,k,idx,q=e;L=parts(i,j,h);l=L[c];Y=matrix(l[k:]+l[:k])[idx]
  for a,X in enumerate(L):
   if a!=c:Y=mul(Y,trace(X))
  v=rat(Y,mul(T[i][0],T[j][0]));assert v[0][0]/v[1][0]==F(q),(e,v);return v
 def tensor_projection(i,m):
  seq=(((m-1)%3,i),(m,i));A=matrix(seq);B=T[i][1][(m+1)%3];D=T[i][0]
  candidates=[]
  for x,a in enumerate(A):
   for y,b in enumerate(B):
    p=mul(a,b)
    if p:
     q=rat(p,D);candidates.append((len(q[0])+len(q[1]),q))
  assert candidates
  return sorted({q for e,q in candidates},key=lambda p:(not(p[0][0] and (p[1][0] and v2(p[0][0]/p[1][0])<0)),len(p[0])+len(p[1])))
 s=[(i,j,[scalar((i,j,q,h))]) for i,j,q,h in E];t=[(e[0],e[1],[open01(e)]) for e in J];d=[(i,m,tensor_projection(i,m)) for i in var for m in range(3)]
 return s,t,d

@lru_cache(None)
def graph_bounds(AA,BB,CC):
 O=sum(1<<j for j in fixed);bad=var
 def upper(edges,legs,unbound=None):
  adj=[0]*48;loop=0
  for i,j in edges:
   if i==j:loop|=1<<i
   else:adj[i]|=1<<j;adj[j]|=1<<i
  X=[(0,O)]
  for i in bad:
   if loop>>i&1:continue
   X.extend((k|(1<<i),v&~adj[i]) for k,v in X[:] if not(k&adj[i]))
  if unbound is not None:X=[(x,z) for x,z in X if not x&unbound]
  V=U[legs[0]] if len(legs)==1 else {a&b for a in U[legs[0]] for b in U[legs[1]]}
  return max((k|(v&w)).bit_count() for k,v in X for w in V)
 Z=[sum(1<<i for i,j in CC if j==m) for m in range(3)]
 return (*[20 if z.bit_count()==16 else upper(AA,(j,),z) for j,z in enumerate(Z)],upper(AA,(0,1)),upper(AA,(1,2)),upper(AA+BB,(0,2)))

def scan(S,T,D,bound=8):
 ans=[];away=[];visits=0
 for rc in (0,1):
  Z=[[(i,j,[(reciprocal(a,b) if rc else (a,b)) for a,b in P]) for i,j,P in v] for v in (S,T,D)]
  todo=[(0,rc)]
  while todo:
   r,k=todo.pop();visits+=1
   def neg(a,b):
    p,q=range_P(a,r,k);u,v=range_P(b,r,k);return q-u<0
   AA,BB,CC=[tuple((i,j) for i,j,P in A if any(neg(a,b) for a,b in P)) for A in Z]
   M=graph_bounds(AA,BB,CC)
   if max(M)<=20:ans.append((rc,r,k,len(AA),len(BB),len(CC),M));continue
   if k==bound:away.append((rc,r,k,len(AA),len(BB),len(CC)));continue
   todo.extend(((r,k+1),(r+(1<<k),k+1)))
 return ans,away,visits
ANS=[]
for d,z in roots.items():
 S,T,D=contractions(z);print('axis',d,'symbolic edges',len(S),len(T),'single-leg witnesses',len(D),flush=True)
 A,B,C=scan(S,T,D);print('axis',d,'covered',len(A),'unresolved',len(B),'nodes',C,'example',B[:4],flush=True)
 ANS.append((d,A,B,C))
(P/'strassen_nested_rational_axes_absolute_gap_all_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
