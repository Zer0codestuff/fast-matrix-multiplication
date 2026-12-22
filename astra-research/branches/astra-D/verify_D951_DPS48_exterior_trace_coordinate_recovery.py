#!/usr/bin/env python3
"""Read all torus coordinates and both pole divisors using exterior atom contractions."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import combinations,product
from verify_D948_DPS48_explicit_palette_torus import model,R,x,y
from scout_D950_DPS48_exterior_pair_invariants import rf,rstr

def main():
 P=model();results=[]
 for a in range(3):
  W=P[a][-1];K={}
  for i,j in product(range(32),repeat=2):
   U,V,d=W[i];u,v,e=W[j]
   K[i,j]=rf(sum(a*b for a,b in zip(V,u)),d)
  F={}
  for n in (2,3,4):
   for j in combinations(range(32),n):
    from itertools import permutations
    for p in permutations(j[1:]):
     A=R.constant(1);B=A;z=(j[0],*p)
     for i,h in zip(z,z[1:]+z[:1]):
      s,t=K[i,h]
      if not s:break
      A*=s;B*=t
     else:
      E=rf(A,B)
      F.setdefault(rstr(E),z)
   print('vertex',a,'k',n,'distinct',len(F),flush=True)
   needs=[(x,R.constant(1)),(R.constant(1),x),(y,R.constant(1)),(R.constant(1),y),
       (R.constant(1),x-1),(R.constant(1),y-1)]
   choices=[]
   for r,s in needs:
    cand=[rf(r*x**i*y**j,s)for i,j in [(0,0)] if s==1]
    if s!=1:
     # x,y and their inverses already separate the boundaries 0 and infinity.
     cand=[rf(c*r*x**max(i,0)*y**max(j,0),s*x**max(-i,0)*y**max(-j,0))for c in (-1,1)for i,j in product(range(-1,2),repeat=2)]
    u=next((k for v in cand if (k:=rstr(v)) in F),None)
    choices.append(None if u is None else dict(request=rstr((r,s)),actual=u,labels=F[u]))
   if all(choices):break
  print(a,choices,flush=True)
  assert all(choices)
  results.append(dict(vertex=a,invariants=choices,max_slots_used=n))
 st=json.dumps(results,indent=2)+'\n';f=Path('verify-D951-DPS48-exterior-trace-coordinate-recovery.json');f.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
