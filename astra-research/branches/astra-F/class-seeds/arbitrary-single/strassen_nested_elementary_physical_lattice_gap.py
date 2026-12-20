#!/usr/bin/env python3
"""Exact counts for one-step nonhomothetic row/column lattices, and attaining flags."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import val,mask,act,subspaces

A={name:(ids,S) for name,ids,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))}
ANS=[]
for name,T in catalog():
 if name not in A:continue
 rows,S=A[name]
 prim=[];wt=[]
 for t in T:
  W=[];V=[]
  for X in t:
   m=min(val(x) for x in X);V.append(m);W.append(mask([Q(x)*Q(2)**(-m) for x in X]))
  assert all(W);prim.append(W);wt.append(sum(V))
 assert [j for j,s in enumerate(wt) if s>=0]==rows
 vals=[]
 for m in range(3):
  for U in subspaces:
   T0=[]
   for W,w in zip(prim,wt,strict=True):
    z=w+int(all(act(W[m],1<<j) in U for j in range(4)))-int(any(act(W[(m-1)%3],u) for u in U))
    T0.append(z)
   count=sum(v<0 for v in T0)
   vals.append((count,m,sorted(U),T0))
 b=min(vals)
 print(name,'best elementary nonhomothetic fractional count',b[0],'leg',b[1],'flag',b[2],'valuation counts',{x:b[3].count(x) for x in sorted(set(b[3]))},flush=True)
 ANS.append((name,b,sorted({n for n,m,U,L in vals})))
(P/'strassen_nested_elementary_physical_lattice_gap_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
