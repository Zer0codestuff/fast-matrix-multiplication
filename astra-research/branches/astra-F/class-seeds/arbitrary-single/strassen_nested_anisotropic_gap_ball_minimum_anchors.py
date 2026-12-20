#!/usr/bin/env python3
"""Independent cross-only graph audit; score DP over union neighborhoods, not atom subsets."""
import json,sys
from pathlib import Path
from itertools import product
from fractions import Fraction
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val
E={n:r for n,*_,r in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'))}
M={n:r for n,*_,r in json.load(open(P/'strassen_nested_middle_leg_open_contractions_m0.json'))}
B={n:I for n,I,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))}
R=[]
for n,T in catalog():
 if n not in B:continue
 I=B[n];W=sum(1<<j for j in I);H=[j for j in range(48) if not(W>>j&1)];U=[[sum(1<<j for j in s) for u,s in stable_subsets(T,I,m)] for m in range(3)]
 def union_max(E0):
  N={z:0 for z in H}
  for i,j in E0:
   assert (i in I)^(j in I)
   if j in N:i,j=j,i
   N[i]|=1<<j
  D={0:0}
  for z in H:
   for u,w in list(D.items()):
    v=u|N[z]; D[v]=max(D.get(v,0),w+1)
  return D
 S=[(i,j) for i,j,v,*r in E[n] if (i in I)^(j in I) and val(Fraction(v))<0]
 Z=[(i,j) for i,j,*v in M[n] if (i in I)^(j in I) and val(Fraction(v[-1]))<0]
 # All high-high stored witnesses are lost under this (a=2,b=0) guaranteed-error metric.
 assert len(S)==256 and len(Z)==96
 D=[union_max(S),union_max(S),union_max(S+Z)]
 Q=[set(x&y for x,y in product(U[a],U[b])) for a,b in [(0,1),(1,2),(0,2)]]
 # P precise, S=W^P relaxed. Every graph scenario gives a packing inequality for S.
 caps={}
 for d,q0 in zip(D,Q):
  for m,k in d.items():
   for q in q0:
    Z0=m&q; b=20-k-q.bit_count()+Z0.bit_count()
    assert b>=0
    if b<Z0.bit_count():caps[Z0]=min(caps.get(Z0,32),b)
 F=0
 for z,b in caps.items():
  if b==0:F|=z
 cap={}
 for z,b in caps.items():
  z&=~F
  if b<z.bit_count():cap[z]=min(cap.get(z,32),b)
 active=0
 for z in cap:active|=z
 free=W&~(active|F)
 C=sorted(cap.items(),key=lambda z:(z[1]-z[0].bit_count(),z[0]));nodes=0;best=-1;opts=[]
 def inner(U,S):
  global nodes,best,opts
  nodes+=1
  h=S.bit_count();lim=h+U.bit_count()
  for m,b in C:
   x=(S&m).bit_count()
   if x>b:return
   lim=min(lim,h+(U&~m).bit_count()+b-x)
  if lim<best:return
  if not U:
   if h>best:best=h;opts=[]
   if h==best:opts.append(S|free)
   return
  p=max((1<<j for j in I if U>>j&1),key=lambda p:sum(bool(p&m) for m,b in C));U^=p
  inner(U,S|p);inner(U,S)
 inner(active,0)
 assert all(all((S&m).bit_count()<=b for m,b in caps.items()) for S in opts)
 print(n,'caps',len(caps),'fixed',F.bit_count(),'active',active.bit_count(),'free',free.bit_count(),'nodes',nodes,'optima',len(opts),'minimum precision-4 anchor count',32-best-free.bit_count(),flush=True)
 R.append(dict(name=n,forced_precise=F,active=active,free_relaxed=free,minimum_precise=32-best-free.bit_count(),nodes=nodes,optimal_relaxed_masks=opts,caps=list(caps.items())))
assert len(R)==13
(P/'strassen_nested_anisotropic_gap_ball_minimum_anchors_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
