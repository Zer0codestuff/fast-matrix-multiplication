#!/usr/bin/env python3
"""Pair-span stripe quotient rank for all rationally gauged Strassen triples."""
from sympy import symbols,Poly,QQ,Matrix
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json
s,t=symbols('s t')
A=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
B=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
C=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
D=[]
for cut, X in [('left-row',B),('right-column',A)]:
    M=[]
    for u,v in zip(X,C):
        f,g,h,k=v
        Y=[s*f+t*h,s*g+t*k]if cut=='left-row'else [s*f+t*g,s*h+t*k]
        M.append([x*y for x in u for y in Y])
    R=Matrix(M)
    Z=[]
    g=Poly(0,t,domain=QQ)
    for K in combinations(range(7),5):
      for h in combinations(range(8),5):
        d=R[K,h].subs(s,1).det(method='domain-ge')
        if not d:continue
        Z.append((K,h,str(d)))
        g=g.gcd(Poly(d,t,domain=QQ))
        if g.degree()<=3 and all(f.degree()==1 for f,r in g.factor_list()[1]):break
      if g.degree()<=3 and all(f.degree()==1 for f,r in g.factor_list()[1]):break
    assert g and all(f.degree()==1 for f,r in g.factor_list()[1])
    inf=R.subs({s:0,t:1}).rank()
    print(cut,g.as_expr(),inf,flush=True)
    D.append(dict(cut=cut,gcd=str(g.as_expr()),at_infinity_rank=inf,minors=Z))
s0=json.dumps(D,indent=2)+'\n';Path('verify-D1177-Strassen-pair-stripe-nonrational-quotients.json').write_text(s0)
print(sha256(s0.encode()).hexdigest())
