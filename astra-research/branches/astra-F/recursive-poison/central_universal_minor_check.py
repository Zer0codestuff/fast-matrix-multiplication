#!/usr/bin/env python3
"""Find polynomial rank-2 obstructions, over Q and mod2, for each marginal separately."""
from itertools import combinations,product
from pathlib import Path
import sys,json,time
from sympy import symbols, Matrix, groebner, expand, Poly
P=Path(__file__).resolve().parent
V=json.loads((P/'central_universal_affine_result.json').read_text())['coefficients_const_and_6']
X=symbols('a b c d e f')
assert len(X)==6
L=[v[0]+sum(c*x for c,x in zip(v[1:],X)) for v in V]
def flat(a,V):
 H=[[0]*16 for _ in range(4)]
 for A,v in zip(product(range(4),repeat=3),V):
  i,j=[b for b in range(3) if b!=a]
  H[A[a]][4*A[i]+A[j]]=v
 return H
def minor(a,b,c):
 return expand(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))
ans=[]
for a in range(3):
 H=flat(a,L);G=flat(a,V)
 vspan=Matrix([[u[k] for u in g] for g in G for k in range(1,7)]).nullspace()
 R=Matrix([[v[0] for v in g] for g in G]);C=R*Matrix.hstack(*vspan)
 F={}
 for rows in combinations(range(4),3):
  for cols in combinations(range(16),3):
   R0=[[H[i][j] for j in cols] for i in rows];t=minor(*R0)
   if not t:continue
   f=Poly(t,X)
   sign=f.LC()
   F[f.monic().as_expr()]=(rows,cols,sign)
 print(a,'constant-column-combo rank',C.rank(),'distinct minors',len(F),flush=True)
 gg=groebner(list(F),*X,order='grevlex',domain='QQ')
 print(a,'groebner char0',list(gg),flush=True)
 ans.append({'axis':a,'constant_part_rank':C.rank(),'unique_minors':len(F),'groebner_char0':list(map(str,gg))})
(P/'central_universal_minor_check_result.json').write_text(json.dumps(ans,indent=2)+'\n')
