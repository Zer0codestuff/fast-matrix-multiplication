#!/usr/bin/env python3
"""Sharper physical-lattice bounds by distinguishing which legs are nonhomothetic."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from itertools import combinations,product
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val,mul
A={name:(length,S,E) for name,edge,high,length,S,E in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'))}
B={name:(ids,S) for name,ids,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))};R=[]
for name,rows in catalog():
 if name not in A:continue
 mx,_,E=A[name];I,_=B[name];W=sum(1<<j for j in I);H=[j for j in range(48) if not(W>>j&1)];adj=[0]*48;loops=0
 for i,j,*t in E:
  if i==j:loops|=1<<i
  else:adj[i]|=1<<j;adj[j]|=1<<i
 V=[(0,W)]
 for j in H:
  if not(loops>>j&1):V.extend((k|(1<<j),z&~adj[j]) for k,z in V[:] if not(k&adj[j]))
 U=[[ (s,sum(1<<j for j in ids)) for s,ids in stable_subsets(rows,I,m)] for m in range(3)]
 mi=[];N=[]
 for m in range(3):
  # Contraction removing leg m: multiply previous factor by current. Remaining tensor
  # can only be transformed by the two unit legs when exactly m is nonhomothetic.
  is_allowed=[]
  for i,t in enumerate(rows):
   X=mul(t[(m-1)%3],t[m],4);Y=t[(m+1)%3]
   if min(val(x) for x in X)+min(val(y) for y in Y)>=0:is_allowed.append(i)
  assert all(i in is_allowed for i in I)
  M=sum(1<<i for i in is_allowed)
  valid=[(k,z) for k,z in V if not(k&~M)]
  best=max(((k|(z&w)).bit_count(),s,k,z&w) for s,w in U[m] for k,z in valid)
  mi.append((m,len(is_allowed)-32,best));N.append(len(valid))
 mu=[]
 for m,n in combinations(range(3),2):
  S={a&b:(s,t) for s,a in U[m] for t,b in U[n]};best=max(((k|(z&v)).bit_count(),S[v],k,z&v) for v in S for k,z in V);mu.append((m,n,best))
 print(name,'one-leg bounds',[(m,k,w[0]) for m,k,w in mi],'two-or-more-leg upper integrals',[(m,n,w[0]) for m,n,w in mu],flush=True)
 R.append((name,mi,mu))
(P/'strassen_nested_robust_fractionality_gap_multileg_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
