#!/usr/bin/env python3
"""Persistent scalar dyadic incompatibilities on B's exact three-dimensional BA charts."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from functools import lru_cache
import sys,json
P=Path(__file__).resolve().parent
K=P.parent.parent/'rank48-public'; B=P.parent.parent.parent/'astra-B';sys.path.insert(0,str(K))
from fractional_term_graph import PATTERNS,independent_exact,packing_lower,primitive
from rational_rank48_small_exchange import catalog
from residual_public_rank16_dyadic_curves import v2
from audit_integrality import counts,target
T0=next(t for nm,t in catalog() if nm=='4x4x4_48_201')
E0=next(r for r in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json')) if r[0]=='4x4x4_48_201')[-1]
L=set(json.load(open(B/'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json'))['partial_slots'])
PS=[[[F(v) for v in R] for R in Q] for Q in json.load(open(B/'DPS48-F37-PROJECTOR-SURFACE-EXACT.json'))['projectors']]
Q=json.load(open(B/'DPS48-BA-TWO-PENCIL-SURFACE-EXACT.json'))
Z=(0,0,0)
def mul(A,B):
 W={}
 for u,c in A.items():
  for v,k in B.items():
   t=tuple(a+b for a,b in zip(u,v));W[t]=W.get(t,0)+c*k
 return {u:c for u,c in W.items() if c}
def add(A,B,sgn=F(1)):
 W=A.copy()
 for e,c in B.items():W[e]=W.get(e,0)+sgn*c
 return {u:c for u,c in W.items() if c}
def scale(A,b):
 return {u:b*c for u,c in A.items() if b*c}
def shift(A,s):
 return {(x,y,z+s):c for (x,y,z),c in A.items()}
def load(A):
 return {(x,y,0):F(z) for x,y,z in A if F(z)}
def app(M,V):
 A=[]
 for R in M:
  W={}
  for a,b in zip(R,V):
   if a:W=add(W,b,a)
  A.append(W)
 return A
def trp(t):return [t[i%4*4+i//4] for i in range(16)]
def ev0(p):
 return sum(a for (x,y,z),a in p.items() if x==0 and y==0)
def sgn(T):
 w,M=primitive([T])[0]
 for m in M:
  if next(v for v in m if v)<0:w=-w;m[:]=[-v for v in m]
 return w,M
OUT=[]
for chart in Q:
 assert chart['commutator_residual_nonzeros']==0 and chart['quotient_dim']==3
 T=[list(map(load,V)) for V0 in (chart['A'],chart['B'],chart['numerators']) for V in V0]
 assert len(T)==144
 T=list(zip(T[:48],T[48:96],map(trp,T[96:]),strict=True))
 D=load(chart['denominator']);assert ev0(D)
 Q0=[[list(map(ev0,A)),list(map(ev0,B)),[ev0(c)/ev0(D) for c in C]] for A,B,C in T]
 assert [sgn(v) for v in Q0]==[sgn(v) for v in T0]
 assert counts(Q0)==target()
 U=[]
 for i,(A,B0,C) in enumerate(T):
  if i in L:
   oldA,oldB=app(PS[0],A),app(PS[1],B0)
   A=[add(add(a,b,F(-1)),shift(b,-1)) for a,b in zip(A,oldA)]
   B0=[add(add(a,b,F(-1)),shift(b,1)) for a,b in zip(B0,oldB)]
  U.append([A,B0,C])
 @lru_cache(None)
 def matrix(seq):
  q,i=seq[-1]
  if len(seq)==1:return U[i][q]
  A=matrix(seq[:-1]);B=U[i][q];R=[]
  for j,k in product(range(4),repeat=2):
   T={}
   for t in range(4):T=add(T,mul(A[4*j+t],B[4*t+k]))
   R.append(T)
  return R
 @lru_cache(None)
 def trace(seq):
  A=matrix(seq);R={}
  for j in range(4):R=add(R,A[5*j])
  return R
 D2=mul(D,D);E={}
 for i,j,z,h0 in E0:
  if i==j:
   P=trace(tuple((k,i) for k in range(3)));r=ev0(P)/ev0(D)
   if v2(r)<0 and P==scale(D,r):E[i,j]=('single',str(r))
   continue
  for h,plan in enumerate(PATTERNS):
   # First cheaply reject contractions whose constant evaluation is integral.
   S=[tuple((k,(i,j)[v]) for k,v in c) for c in plan]
   P=[trace(q) for q in S];r=F(1)
   for a in P:r*=ev0(a)
   r/=ev0(D2)
   if not r or v2(r)>=0:continue
   p={Z:F(1)}
   for a in P:p=mul(p,a)
   if p==scale(D2,r):
    E[i,j]=(h,str(r));break
 W=list(sorted(E));best,steps=independent_exact(48,W);f,L0=packing_lower(48,W,300)
 print('BA chart',chart['auto'],'constant negative edges',len(E),'max compatible',len(best),'packing',len(L0),flush=True)
 OUT.append({'auto':chart['auto'],'original_baseline_factors_coincide':True,'exact_const_edges':[(i,j,v,q) for (i,j),(v,q) in sorted(E.items())],'independent_max':len(best),'clique_cover':L0,'self_loops':f})
Path(__file__).with_name('strassen_nested_partial_projector_three_parameter_const_edges_m0.json').write_text(json.dumps(OUT,indent=1)+'\n')
