#!/usr/bin/env python3
"""Prove each full paired-factor span rank 48 over all characteristic-zero D!=0."""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import hashlib,json,numpy as np
from sympy import QQ
from sympy.polys.rings import ring
from verify_D823_DPS48_stochastic_rounding_variance import load
from verify_D858_fixed_output_dps_tangent import ints

def main():
 R,x,y=ring("x,y",QQ);H=Path("verify-D881-DPS48-fixed-U-rational-surface.json");z=json.loads(H.read_bytes())
 D=sum(c*x**a*y**b for (a,b),c in z["denominator"])
 L=[p for p,e in D.factor_list()[1]]
 Z=[R.zero]*1536
 for (a,b),row in z["numerator"]:
  k=x**a*y**b
  for i,q in row:Z[i]+=q*k
 M=[[],[],[]]
 U,_=ints([t[0]for t in load()])
 for i in range(48):
  M[0].append([R(int(q)) for q in U[i]])
  M[1].append(Z[i*32:i*32+16]);M[2].append(Z[i*32+16:i*32+32])
 def divide(g):
  if not g:return g
  for t in L:
   while not g.rem(t):g=g.exquo(t)
  return g.monic()
 def shorten(V):
  g=R.zero
  for v in V.values():
   g=g.gcd(v)
   if g==R.one:return V
  if not g:return V
  q=divide(g);d=g.exquo(q)
  if set(d)=={(0,0)} and d[(0,0)]==1:return V
  return {i:v.exquo(d)for i,v in V.items()}
 for a in range(3):M[a]=[shorten({j:v for j,v in enumerate(C)if v})for C in M[a]]
 ranks=[];first=None
 for x0,y0 in ((0,1),(1,2),(2,0)):
  V=[shorten({16*i+j:u*v for i,u in A.items()for j,v in B.items()})for A,B in zip(M[x0],M[y0])]
  S=list(range(48));steps=[]
  used=set()
  for k in range(48):
   cnt=Counter(i for v in V for i in v)
   cand=sorted((cnt[i]*len(v),len(v),i,j)for j,v in enumerate(V)for i in v)
   for cost,n,i,j in cand:
    q=V[j][i]
    if divide(q)==R.one:break
   else:
    print(x0,y0,'stall',k,'sizes',[len(v)for v in V],flush=True);break
   W=V.pop(j);owner=S.pop(j)
   assert i not in used
   used.add(i);steps.append([i,owner,str(q),cost])
   for t,C in enumerate(V):
    if i not in C:continue
    a=C[i];C={h:q*C.get(h,R.zero)-a*W.get(h,R.zero)for h in C.keys()|W.keys() if h!=i}
    V[t]=shorten({h:b for h,b in C.items()if b})
  ranks.append(dict(axes=[x0,y0],pivots=steps,rank_lower=len(steps)))
  print(x0,y0,len(steps),flush=True)
 doc=dict(surface_sha256=hashlib.sha256(H.read_bytes()).hexdigest(),ranks=ranks)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D884-localized-pairspans.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
