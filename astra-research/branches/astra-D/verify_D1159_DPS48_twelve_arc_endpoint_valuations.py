#!/usr/bin/env python3
"""All finite and infinite scalar specializations of the exact 12-product crossing arc."""
import json
from pathlib import Path
from collections import Counter
from sympy import symbols,Poly,QQ
from hashlib import sha256
y,z=symbols('y z')
F=QQ.alg_field_from_poly(Poly(z*z-z+1,z))
p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
D=json.loads(p.read_text())
def poly(Y):
    return Poly.from_list([F.convert(__import__('fractions').Fraction(a))+F.convert(__import__('fractions').Fraction(b))*F.unit for a,b in Y[::-1]],y,domain=F)
T=[]
for x in D['factors']:
    d=poly(x['den']); U=[poly(t)for t in x['num']if any(a!='0'or b!='0'for a,b in t)]
    assert U and d
    u=U[0]
    for v in U[1:]:u=u.gcd(v)
    e=Counter({str(q.monic().as_expr()):k for q,k in u.factor_list()[1]})
    for q,k in d.factor_list()[1]:e[str(q.monic().as_expr())]-=k
    e['infinity']=int(d.degree()-max(t.degree()for t in U))
    T.append(e)
Q=[]
for h in range(12):
  q=Counter()
  for e in T[3*h:3*h+3]:q.update(e)
  Q.append(q)
L=[]
for f in sorted(set().union(*(dict(x)for x in Q))):
    v=[s[f]for s in Q]
    if not any(v):continue
    print(f,v,flush=True)
    L.append((f,v))
X=dict(exact_source=sha256(p.read_bytes()).hexdigest(),leaf_order=D['W'],valuation_rows=L,
       regular_drops=[f for f,v in L if min(v)>=0 and max(v)>0])
s=json.dumps(X,indent=2)+'\n';Path('verify-D1159-DPS48-twelve-arc-endpoint-valuations.json').write_text(s)
print(sha256(s.encode()).hexdigest())
