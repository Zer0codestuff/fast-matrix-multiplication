#!/usr/bin/env python3
from pathlib import Path
import numpy as np,json
from itertools import product
from verify_D948_DPS48_explicit_palette_torus import model,R,x,y
from scout_D950_DPS48_exterior_pair_invariants import rf,rstr

def order(z,g):
 if not z:return None
 w=0
 while z%g==0:z//=g;w+=1
 return w
def main():
 P=model()
 for a in range(3):
  W=P[a][-1];K={}
  for i,j in product(range(32),repeat=2):
   U,V,d=W[i];u,v,e=W[j]
   f=sum(a*b for a,b in zip(V,u))
   if not f:continue
   n,g=rf(f,d)
   K[i,j]=tuple(order(n,t)-order(g,t)for t in (x-1,y-1))
  Q=[0]*32;B=list(range(32))
  for k in range(32):
   upd=False
   for (i,j),(c,d) in K.items():
    if Q[i]+c+d<Q[j]:
     Q[j]=Q[i]+c+d;B[j]=i;upd=j
   if upd is False:break
  if upd is not False:
    z=upd
    for _ in range(32):z=B[z]
    v=[z];u=B[z]
    while u!=z:v.append(u);u=B[u]
    v=v[::-1]
    print(a,'negative',v,[K[i,j]for i,j in zip(v,v[1:]+v[:1])],flush=True)
  else:print(a,'no negative cycle',Q,flush=True)
if __name__=='__main__':main()
