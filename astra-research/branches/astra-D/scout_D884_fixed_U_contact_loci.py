#!/usr/bin/env python3
"""Check all pair contacts in each variable leg of the exact fixed-U chart on D != 0."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,hashlib
import sympy as s
from sympy.polys.rings import ring

def main():
 R,x,y=ring("x,y",s.QQ)
 H=Path("verify-D881-DPS48-fixed-U-rational-surface.json");z=json.loads(H.read_bytes())
 D=sum(c*x**a*y**b for (a,b),c in z["denominator"])
 L=[p for p,e in D.factor_list()[1]]
 Z=[R.zero]*1536
 for (a,b),row in z["numerator"]:
  k=x**a*y**b
  for i,q in row:Z[i]+=q*k
 V=[[Z[i*32+j*16:i*32+(j+1)*16] for i in range(48)] for j in range(2)]
 for F in V:
  for i,U in enumerate(F):
   g=R.zero
   for f in U:g=g.gcd(f)
   assert g
   gprim=g
   for t in L:
    while not gprim.rem(t):gprim=gprim.exquo(t)
   assert set(gprim)=={(0,0)}
   F[i]=[p.exquo(g) for p in U]
 def dstrip(g):
  for t in L:
   while not g.rem(t):g=g.exquo(t)
  return g.monic()
 def pmin(X,Y):
  out=set()
  for a,b in combinations(range(16),2):
   g=X[a]*Y[b]-X[b]*Y[a]
   if not g:continue
   g=dstrip(g)
   if g==R.one:return {R.one}
   out.add(g)
  return out
 def gbez(P):
  # All retained factors are simple low degrees. Include one equation that makes D a unit.
  if R.one in P:return None
  xx,yy,z0=s.symbols('x y z')
  expr=[t.as_expr() for t in P];expr.append(1-z0*D.as_expr())
  B=s.groebner(expr,z0,xx,yy,domain=s.QQ)
  return [str(p.as_expr()) for p in B.polys] if list(B)!=[s.S.One] else None
 out=[]
 for a in range(3):
  CC=Counter();res=[]
  for i,j in combinations(range(48),2):
   X=pmin(V[0][i],V[0][j]) if a in (0,2) else set()
   if R.one in X:CC['unit_minor']+=1;continue
   Y=pmin(V[1][i],V[1][j]) if a in (1,2) else set()
   if R.one in Y:CC['unit_minor']+=1;continue
   P=X|Y
   B=gbez(P)
   if B is None:CC['unit_ideal']+=1;continue
   res.append([i,j,B]);CC['locus']+=1
  out.append([a,dict(CC),res]);print(a,dict(CC),res[:10],flush=True)
 doc=dict(surface_sha256=hashlib.sha256(H.read_bytes()).hexdigest(),kind=['V','W','V and W'],all_pairs=out)
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D884-fixed-U-contact-loci.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
