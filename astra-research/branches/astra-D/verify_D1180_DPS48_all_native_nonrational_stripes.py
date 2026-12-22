#!/usr/bin/env python3
"""All native (partial) spectral stripes pull back to nonrational physical matrix lines."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from hashlib import sha256
import json
from sympy import QQ,Poly,symbols
from sympy.polys.matrices import DomainMatrix
pre=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(pre[:pre.index('D=json.loads')])
z=symbols('z');F=QQ.alg_field_from_poly(Poly(z*z-z+1,z))
cv=lambda v:F.convert(int(v[0]))+F.convert(int(v[1]))*F.unit
def rf(X):return DomainMatrix(X,(len(X),len(X[0])),F)
def j0(v):
 a=list(map(str,v.to_list()))
 return a if a else ['0']
Dnative=[]
for h in range(48):
  Y=[[mm(mm(A,[[(int(z),0)for z in row]for row in M]),S)for M in U]for U in G[2,h]]
  T=[]
  for s in range(4):
    ray=V[2][h][s];j=next(j for j,x in enumerate(ray)if any(x))
    R=cv(ray[j]);T.append([cv(v[j][s//2][s%2])/R for v in Y])
  Q=[]
  for axis,f in product(range(2),repeat=2):
    ix=[i for i in range(4)if (i//2 if axis==0 else i%2)!=f]
    K=rf([T[i]for i in ix]).nullspace().to_list();assert len(K)==2
    P=[([u[i],u[2+i]] if axis==0 else [u[2*i],u[2*i+1]])for u,i in product(K,range(2))]
    assert rf(P).rank()==1
    w=next(u for u in P if any(u));assert all(w)
    w=w[1]/w[0];assert len(w.to_list())==2 and w.to_list()[0]
    Q.append(dict(axis=axis,selected=f,chart_slope=j0(w)))
  Dnative.append(dict(h=h,pullback=Q))
# Match the sectors of the original 7-product native subtotal by exact coefficients.
p=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(p.read_bytes());assert D['denominator']==1
U=np.array(D['term_factors'],np.int64).reshape(48,7,3,4,2,4,2).transpose(0,1,2,3,5,4,6).reshape(48,7,3,16,2,2)
for h in range(48):
   C0={}
   for t,a in product(range(7),range(3)):
      l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
      T=[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U[h,t,a]]
      for s in range(4):
         ray=V[a][h][s];j=next(j for j,v in enumerate(ray)if any(v))
         F0=[cv(M[s//2][s%2])for M in T]
         c=F0[j]/cv(ray[j])
         assert all(c*cv(x)==y for x,y in zip(ray,F0))
         C0[t,a,s]=c
   R=[]
   for a,b,c in product(range(4),repeat=3):
      v=sum((C0[t,0,a]*C0[t,1,b]*C0[t,2,c]for t in range(7)),F.zero)
      u=a//2==c//2 and b%2==c%2 and a%2==b//2
      assert bool(v)==u
      if u:
        c0=list(map(Fraction,j0(v)))
        assert all(x.denominator%2 for x in c0) and any(x.numerator%2 for x in c0)
        R.append((a//2,a%2,b%2,j0(v)))
   Dnative[h]['native_match_weights']=R
O=dict(det_field='z²-z+1',physical_stripes=192,native_tensor_sector_checks=48*64,
       source_pin=sha256(p.read_bytes()).hexdigest(),native=Dnative)
s0=json.dumps(O,separators=(',',':'))+'\n';p=Path('verify-D1180-DPS48-all-native-nonrational-stripes.json');p.write_text(s0)
print(sha256(s0.encode()).hexdigest())
