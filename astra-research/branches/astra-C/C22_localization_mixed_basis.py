"""Avoid the polynomial chart denominators in the C27 fresh mixed pivot."""
from itertools import product
import json
from sympy import factor
from C22_symbolic_seventh import Prior,fresh_B,Seventh,C,fixed,as_tuple,co,canonical,zero
from collections import Counter

S=Prior();K0=fresh_B(S);
F={};r=[]
for u,v in product(list(product(range(2),range(8))),repeat=2):
 _,u,v=canonical(('null',(),0),u,v);x=2*co(0,1,('boundary',(2,),14),u,v)-co(0,1,('boundary',(2,),16),u,v);F[u,v]=x
 y=K0.get((u,v),zero)
 assert bool(x)==bool(y),(u,v,x,y)
 if y:r.append(x/y)
assert r and all(x==r[0] for x in r);S.fresh_b=F
p=json.loads((C/'C-FMM-26-seventh-pivot-orbits-n40-mixed.json').read_text());P=Counter(as_tuple(z) for z,i in p['tagged']);J=Seventh(S,1,P)
out=dict(fresh_scale=str(factor(r[0].as_expr())),det_fixed=str(factor(J.det0.as_expr())),det_standard=str(factor(J.det1.as_expr())),coefficients=len(F));print(out)
(C/'C-FMM-33-localization-mixed-basis.json').write_text(json.dumps(out,indent=2)+'\n')
