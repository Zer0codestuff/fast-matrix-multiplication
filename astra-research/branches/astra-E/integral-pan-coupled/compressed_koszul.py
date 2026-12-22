#!/usr/bin/env python3
"""Short A-projections, deterministic exact field arithmetic."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from cluster_koszul import assemble,C,koszul
from triple_koszul import reduce
from itertools import product
from random import Random
from math import comb
import json
p=101
from oriented import fixture
def source(name,sgn):
 if name=='triangle':return assemble([(0,1,2)],(1,))
 if name=='triangle_oriented':
  G,*_=fixture(0)
  TT,n=assemble([(0,1,2)],(1,))
  return [TT[i]for i in G],n
 if name=='pair_oriented':
  G,*_=fixture(0)
  TT,n=assemble(C['pair'],(1,sgn))
  return [TT[i]for i in G]+[TT[16+i]for i in G],n
 touch=[1]*len(C[name]);touch[-1]=sgn
 return assemble(C[name],touch)
def probe(name,len_d,j,sign,tries=15):
 Q,n=source(name,sign)
 J=[reduce([t[a]for t in Q],n,p)for a in range(3)]
 d=len_d;s=comb(d-1,j)
 R=Random(471+19*d+2*j+sign)
 best=(0,None)
 for z in range(tries):
  V={k:{i:x for i in range(d)if(x:=R.randrange(-2,3))}for k in range(n)}
  P=[]
  for A,B,C1 in Q:
   Z={}
   for t,x in A.items():
    for k,y in V[t].items():Z[k]=Z.get(k,0)+x*y
   P.append([Z,B,C1])
  k=koszul(P,[list(range(d)),J[1],J[2]],p,j)
  if k>best[0]:best=k,V
  if (k+s-1)//s==len(Q):break
 print(json.dumps(dict(name=name,sign=sign,base_dims=list(map(len,J)),d=d,j=j,rank=best[0],
                       scale=s,lower=(best[0]+s-1)//s,upper=len(Q), V=best[1] if (best[0]+s-1)//s==len(Q) else None)),flush=True)
if __name__=='__main__':
 for name in sys.argv[1:] or ('triangle_oriented','pair_oriented','pair','book','chain','tri_star','tetra'):
  for d,j in ((3,1),(5,2),(7,3),(9,4)):
   probe(name,d,j,1,5 if d<8 else 2)
