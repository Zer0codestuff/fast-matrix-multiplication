#!/usr/bin/env python3
"""Exact fractionality graph on the nonhomothetic-gauge subspace charts."""
from pathlib import Path
from itertools import combinations_with_replacement
import json,sys,math
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from fractional_term_graph import primitive,PATTERNS,cycle_trace

def order_int(a):
 return (abs(a)&-abs(a)).bit_length()-1

def v2(q):
 q=Q(q)
 if not q:return 999999
 return order_int(q.numerator)-order_int(q.denominator)

def graph(T):
 W=primitive(T);V=range(len(T));E=[];Ad=[0]*len(T);loops=0
 for i,j in combinations_with_replacement(V,2):
  wi,Mi=W[i];wj,Mj=W[j];z=wi*wj;n=v2(z);M=(Mi,Mj)
  if i==j:
   x=wi*cycle_trace(Mi)
   if v2(x)<0:loops|=1<<i;E.append((i,j,str(x),'single'));continue
  if n>=0:continue
  d=1<<(-n)
  for k,plan in enumerate(PATTERNS):
   r=math.prod(cycle_trace([M[v][m] for m,v in cyc],d) for cyc in plan)%d
   if r:
    x=z*math.prod(cycle_trace([M[v][m] for m,v in cyc]) for cyc in plan)
    assert v2(x)<0
    E.append((i,j,str(x),k))
    if i==j:loops|=1<<i
    else:Ad[i]|=1<<j;Ad[j]|=1<<i
    break
 return E,Ad,loops

A={name:(ids,S) for name,ids,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))}
ANS=[]
for name,T in catalog():
 if name not in A:continue
 rows,S=A[name];O=sum(1<<j for j in rows);other=[j for j in range(48) if not(O>>j&1)];assert len(other)==16
 E,adj,loops=graph(T);assert all(not(adj[j]&O) and not(loops>>j&1) for j in rows)
 W=[(0,O)]
 for j in other:
  if loops>>j&1:continue
  W.extend((k|(1<<j),z&~adj[j]) for k,z in W[:] if not(adj[j]&k))
 B=[]
 for leg,(mx,cert) in enumerate(S):
  v0=0
  # Sparse archive lists only SUBSPACES maximizing cardinality. Re-enumerate all 65 for exact largest independent sets.
  from strassen_nested_robust_cyclic_algebra_utility import stable_subsets
  A0=stable_subsets(T,rows,leg)
  assert max(len(S0) for U,S0 in A0)==mx
  for U,S0 in A0:
   allowed=sum(1<<j for j in S0);best=max(((k|(z&allowed)).bit_count(),k,z&allowed) for k,z in W)
   B.append((leg,U,best[0],best[1],best[2]))
 mx=max(r[2] for r in B)
 print(name,'2-adic edges',len(E),'high-only independent sets',len(W),'nonhomothetic upper integral',mx,'lower fractional',48-mx,flush=True)
 ANS.append((name,len(E),len(W),mx,B,E))
(P/'strassen_nested_robust_fractionality_gap_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
