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
 print(name,W)
 for h in U:print(len(h),*h)
 print(W)
 for a,b in product([1,2,3],[0,1,2]):
  A0=[a if W>>i&1 else b for i in range(48)];C0=[0 if W>>i&1 else -2 for i in range(48)]
  def keep(i,j,v):return val(Q(v))<min(A0[i]+C0[j],A0[j]+C0[i],A0[i]+A0[j])
  S=[(i,j) for i,j,v,*r in E[name] if keep(i,j,v)]
  Z=[(i,j) for i,j,*v in M[name] if keep(i,j,v[-1])]
  print(a,b,len(S),len(Z),*(u for i,j in S+Z for u in (i,j)))
