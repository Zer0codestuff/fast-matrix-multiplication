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
 # Only protected good anchors require 4 Z2 precision. Others require 2 Z2.
 def bound(A,D,Q):
  return max(k+(q&~(m&A)).bit_count() for m,k in D.items() for q in Q)
 def three(A):return [bound(A,d,q) for d,q in zip(D,Q)]
 assert three(W)==[20,20,20]
 cand=[]
 for order in (I,I[::-1],sorted(I,key=lambda j:sum(j in e for e in S+Z)),sorted(I,key=lambda j:-sum(j in e for e in S+Z))):
  A=W
  for j in order:
   H0=A^(1<<j)
   if max(three(H0))<=20:A=H0
  cand.append(A)
 A=min(cand,key=lambda A:(A.bit_count(),A));Q0=three(A);assert Q0==[20,20,20]
 print(n,[len(d) for d in D],A.bit_count(),[j for j in I if A>>j&1],flush=True)
 R.append((n,A,A.bit_count(),[len(d) for d in D],Q0))
assert len(R)==13
(P/'strassen_nested_anisotropic_gap_ball_cross_audit_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
