#!/usr/bin/env python3
from ternary_pan import U,V,W
from cluster_koszul import koszul
from itertools import product
from math import comb
import json
def target(w):
 T=[]
 for b in (0,1):
  for R in zip(U,V,W):
   T.append([{4*b+i:-x if a==0 else x for i,x in enumerate(v)if x}for a,v in enumerate(R)])
 for i in (0,3):
  for _ in range(2):
   T.append([{i:w if a==0 else 1,i+4:w if a==0 else 1}for a in range(3)])
 return T
for w in (-1,1):
 T=target(w);J=[list(range(8))for _ in range(3)]
 for k in range(1,5):
  r=koszul(T,J,101,k);v=comb(7,k)
  print(json.dumps(dict(sign=w,exterior=k,rank=r,per_atom=v,lower=(r+v-1)//v,upper=18)))
