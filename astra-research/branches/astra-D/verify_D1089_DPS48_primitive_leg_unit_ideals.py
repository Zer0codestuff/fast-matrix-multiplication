#!/usr/bin/env python3
"""Find native inactive coordinates in all independent-vertex coefficient representations."""
import json,hashlib
from pathlib import Path
from sympy import symbols,groebner,factor,QQ
x,y,z=symbols('x y z')
def main():
 P=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(P.read_text())['slot_factors'];O=[]
 for a in range(3):
  b=(a+1)%3
  guard=x*y*(x-1 if a!=1 else 1)*(y-1 if b!=1 else 1)
  for h,S in enumerate(D):
   F=[sum(k*x**j[a]*y**j[b]for j,k in c)for _,c in S[a]]
   L=groebner(F+[1-z*guard],z,x,y,domain=QQ,order='grevlex')
   if str(L.polys[0].as_expr())=='1':continue
   L=groebner(F+[1-z*guard],z,x,y,domain=QQ,order='lex')
   U=[str(factor(p.as_expr()))for p in L.polys]
   O.append(dict(axis=a,slot=h,basis=U))
   print(O[-1],flush=True)
 f=Path('verify-D1089-DPS48-primitive-leg-unit-ideals.json')
 s=json.dumps(dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),all_checks=144,nonunit_ideals=O),indent=2)+'\n'
 f.write_text(s);print('bad loci',len(O),hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
