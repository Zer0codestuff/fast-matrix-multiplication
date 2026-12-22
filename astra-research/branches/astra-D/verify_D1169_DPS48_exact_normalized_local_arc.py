#!/usr/bin/env python3
"""Check the exact normalized one-parameter coordinate and the 24 fixed gauges."""
from pathlib import Path
from fractions import Fraction as Q
import json
from hashlib import sha256
x=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
Y=json.loads(x.read_text());W=Y['W']
def V(d):return [tuple(map(Q,r))for r in d]
def trim(b):
 a=list(b)
 while a and not any(a[-1]):a.pop()
 return a
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def mul(x,y):
 a,b=x;c,d=y
 return a*c-b*d,a*d+b*c+b*d
check=[]
for h,u in enumerate(W):
 for a in (1,2):
  F=Y['factors'][3*h+a]
  d=V(F['den']);N=[V(t)for t in F['num']]
  j=next(j for j,r in enumerate(N)if any(r[0]))
  w=N[j][0]
  assert trim(mul(w,d0)for d0 in d)==trim(N[j])
  check.append((u,a,j,tuple(map(str,w))))
h=W.index(39);F=Y['factors'][3*h+1];d=V(F['den']);N=V(F['num'][2]);w=N[0];j=2
C=[mul(w,t)for t in d]+[(Q(0),Q(0))]
for i,v in enumerate(d,1):C[i]=add(v,C[i])
assert trim(C)==trim(N)
O=dict(target_sha=sha256(x.read_bytes()).hexdigest(),fixed_BC_gauge_coordinates=check,
       free_coordinate=(39,1,2),free_coordinate_base=tuple(map(str,w)),
       free_coordinate_explicit_numerator=F['num'][2],free_coordinate_denominator=F['den'])
s=json.dumps(O,indent=2)+'\n';Path('verify-D1169-DPS48-exact-normalized-local-arc.json').write_text(s)
print(sha256(s.encode()).hexdigest())
