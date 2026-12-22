#!/usr/bin/env python3
"""Pair-plane intersection menu via every scalar leg ray collision of the D1069 tape."""
from pathlib import Path
from itertools import combinations
import sympy as sp,json,hashlib
x,y,z=sp.symbols('x y z')
def run():
 p=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(p.read_bytes())['slot_factors'];O=[]
 for a in range(3):
  b=(a+1)%3
  G=x*y*(x-1 if a!=1 else 1)*(y-1 if b!=1 else 1)
  V=[[sum(k*x**j[a]*y**j[b]for j,k in c)for _,c in S[a]]for S in D]
  for i,j in combinations(range(48),2):
   U,W=V[i],V[j]
   F=[sp.expand(U[k]*W[l]-U[l]*W[k])for k,l in combinations(range(16),2)if U[k] and W[l]or U[l]and W[k]]
   if any(bool(f) and not f.free_symbols and int(f)%2 for f in F):continue
   L=sp.groebner([1-z*G]+F,z,x,y,modulus=2,order='grevlex')
   if L.polys[0].as_expr()==1:continue
   L=sp.groebner([1-z*G]+F,z,x,y,modulus=2,order='lex')
   H=[str(sp.factor(u.as_expr()))for u in L.polys]
   O.append(dict(axis=a,slots=[i,j],basis=H));print(O[-1],flush=True)
 f=Path('scout-D1096-DPS48-independent-vertex-mod2-pair-ray-loci.json')
 q=json.dumps(dict(source_sha=hashlib.sha256(p.read_bytes()).hexdigest(),coefficient_characteristic=2,all_checks=3*48*47//2,pair_collision_loci=O),indent=2)+'\n';f.write_text(q)
 print('allowed curves/points',len(O),hashlib.sha256(q.encode()).hexdigest())
if __name__=='__main__':run()
