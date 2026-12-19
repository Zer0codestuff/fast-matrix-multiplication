"""Evaluate the local cyclic separating functionals directly in QQ[5 variables]."""
from itertools import product
import json
from pathlib import Path
from sympy import QQ, symbols, Poly, sympify
u,k,q,s,t=symbols('u k q s t');symbols0=(u,k,q,s,t)
A,B,C,D,E=range(5)
def dot(*components):return {j:v for j,v in components}
def zeros(p,subst={}):return Poly(p.subs(subst) if hasattr(p,'subs') else p,*symbols0,domain=QQ).is_zero
def add(a,b):
 c=a.copy()
 for n,v in b.items():c[n]=c.get(n,0)+v
 return c
S={str(v):v for v in symbols0}
for num,path in [(442,'C-FMM-442-dual-triplet-cyclic-dual.json'),(443,'C-FMM-443-dual-triplet-cyclic-kzero.json')]:
 data=json.loads(Path(path).read_text());subst={k:0} if num==443 else {}
 W=[(ij,sympify(p,locals=S)) for ij,p in data['weights']]
 def f(X,Y,Z):
  ss=0
  for (i,j,l),v in W:
   for a,b,c in [(i,j,l),(l,i,j),(j,l,i)]: ss+=v*X.get(a,0)*Y.get(b,0)*Z.get(c,0)
  return ss
 R_L=[dot((B,1),(D,-k)),dot((A,1),(C,q*s/2),(D,-t/2))]
 R_R=[dot((C,1),(E,-k)),dot((A,1),(B,q*t/2),(E,-s/2))]
 Q=[(dot((C,1)),dot((B,1))),(dot((C,-1),(E,u)),dot((B,-1),(D,u))),(dot((D,1)),dot((E,1)))]
 for G in [dot((j,1)) for j in range(5)]:
  for L,R in [*product(R_L,R_R),*Q]:assert zeros(f(G,L,R),subst),(num,G,L,R)
 V=[dot((A,s),(B,1)),dot((A,t),(C,1))]
 for H in product(V,repeat=3):assert zeros(f(*H),subst),(num,H)
 gap=sympify(data['gap'],locals=S)
 assert zeros(f(dot((A,1)),dot((B,1)),dot((E,1)))-f(dot((A,1)),dot((D,1)),dot((C,1)))-gap,subst),num
 print(num,len(W),gap,flush=True)
