#!/usr/bin/env python3
"""Immutable Koszul blocks in the Fano presentation of one oriented core."""
from itertools import product,combinations,permutations
from math import comb
from fractions import Fraction
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from triple_koszul import reduce
import json
p=101
head=(1,2,4)
fano=[(a,b,a^b) for a,b in product(range(1,8),repeat=2)if a!=b]
allowed={
 'one':[(1,2,4)],
 'cycles':[(1,2,4),(2,4,1),(4,1,2)],
 'permutations':list(permutations(head)),
 'full_corner':list(product(head,repeat=3)),
 'same_edge_pair_legs':[T for T in product(range(1,8),repeat=3) if any(sum(x==y for x,y in zip(T,V))>=2 for V in [(1,2,4),(2,4,1),(4,1,2)])],
 'two_head_legs':[T for T in product(range(1,8),repeat=3)if sum(x in head for x in T)>=2],
}
def compile(j):
 left=list(combinations(range(1,8),j))
 right={y:i for i,y in enumerate(combinations(range(1,8),j+1))}
 def loc(a,b,c):
  for i,I in enumerate(left):
   if a in I:continue
   yield (i*7+b-1,right[tuple(sorted((*I,a)))]*7+c-1,(-1)**sum(x<a for x in I))
 M=[{}for _ in range(len(left)*7)]
 for a,b,c in fano:
  for i,k,s in loc(a,b,c):M[i][k]=M[i].get(k,0)+s
 return M,len(right)*7,loc
if __name__=='__main__':
 for j in (1,2,3):
  M,n,loc=compile(j)
  for tag,X in allowed.items():
   support={t[:2]for a,b,c in X for t in loc(a,b,c)}
   rows={k for i,k in support};cols={i for i,k in support}
   G=[{k:v for k,v in x.items()if k not in rows}for x in M]
   r0=len(reduce(G,n,p))
   r1=len(reduce([x for i,x in enumerate(M)if i not in cols],n,p))
   r2=len(reduce([x for i,x in enumerate(G)if i not in cols],n,p))
   low=r0+r1-r2
   print(json.dumps(dict(j=j,scope=tag,immutable=low,per_atom=comb(6,j),lower=(low+comb(6,j)-1)//comb(6,j),unperturbed=len(reduce(M,n,p)))))
