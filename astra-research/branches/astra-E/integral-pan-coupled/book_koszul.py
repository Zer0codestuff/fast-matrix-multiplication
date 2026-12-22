#!/usr/bin/env python3
"""Find an additive Koszul certificate under a common-head book projection."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from cluster_koszul import koszul
from itertools import product
from random import Random
from math import comb
import json
p=101
L=list(range(1,8))
fano=[(a,b,a^b) for a,b in product(L,repeat=2)if a!=b]
def check(d,j,kill,remove,p):
 r=Random(471+19*d+2*j+kill+sum(remove))
 B=[i for i in L if len(remove)<2 or i!=remove[1]]
 C=[i for i in L if len(remove)<3 or i!=remove[2]]
 def one(a,L):return {L.index(a):1}
 J=[list(range(d)),list(range(len(B))),list(range(len(C)))]
 best=None
 for z in range(90):
  V=[{}if kill and a==remove[0]else
    {i:x for i in range(d)if(x:=r.randrange(-2,3))} for a in range(1,8)]
  Q=[(V[a-1],one(b,B),one(c,C))for a,b,c in fano if b in B and c in C]
  k=koszul(Q,J,p,j)
  if best is None or k>best[0]:best=k,V
 return dict(d=d,j=j,kill_A_head=kill,remove=remove,B_dim=len(B),C_dim=len(C),
   rank=best[0],scale=comb(d-1,j),V=best[1],prime=p)
if __name__=='__main__':
 for remove in [(1,2,4),(1,2),(1,)]:
  for kill in (True,False):
   for d,j in ((3,1),(4,1),(5,2)):
    print(json.dumps(check(d,j,kill,remove,p)),flush=True)
