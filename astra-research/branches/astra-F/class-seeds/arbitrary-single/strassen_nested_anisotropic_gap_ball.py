#!/usr/bin/env python3
"""Finite robust graph bounds on weighted 2-adic neighborhoods."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from itertools import product
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val
E={name:x for name,*_,x in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'))}
M={name:x for name,*_,x in json.load(open(P/'strassen_nested_middle_leg_open_contractions_m0.json'))}
B={name:(ids,S) for name,ids,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))};R=[]
for name,T in catalog():
 if name not in B:continue
 I,_=B[name];W=sum(1<<j for j in I);H=[j for j in range(48) if not(W>>j&1)];U=[[sum(1<<j for j in s) for u,s in stable_subsets(T,I,m)] for m in range(3)]
 pre={(m,n):set(x&y for x in U[m] for y in U[n]) for m,n in [(0,1),(1,2),(0,2)]}
 def upper(M0,legs):
  adj=[0]*48;loops=0
  for i,j,*t in M0:
   if i==j:loops|=1<<i
   else:adj[i]|=1<<j;adj[j]|=1<<i
  V=[(0,W)]
  for j in H:
   if not(loops>>j&1):V.extend((k|(1<<j),z&~adj[j]) for k,z in V[:] if not(k&adj[j]))
  return max((k|(z&w)).bit_count() for k,z in V for w in pre[legs])
 out=[]
 for a,b in product([1,2,3],[0,1,2]):
  A0=[a if W>>i&1 else b for i in range(48)];C0=[0 if W>>i&1 else -2 for i in range(48)]
  def keep(i,j,v):return val(Q(v))<min(A0[i]+C0[j],A0[j]+C0[i],A0[i]+A0[j])
  S=[(i,j) for i,j,v,*r in E[name] if keep(i,j,v)]
  Z=[(i,j) for i,j,*v in M[name] if keep(i,j,v[-1])]
  T0=(upper(S,(0,1)),upper(S,(1,2)),upper(S+Z,(0,2)))
  out.append((a,b,len(S),len(Z),T0));
 print(name,out,flush=True)
 R.append((name,out))
(P/'strassen_nested_anisotropic_gap_ball_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
