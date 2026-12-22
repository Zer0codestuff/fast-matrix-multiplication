"""Descale all six D948 formal parameters, prove exact identity over integer polynomials."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,lcm
from collections import Counter
from hashlib import sha256
import json
from flint import fmpz_mpoly_ctx as C
p=Path(__file__).parent
def read(n,h):
 raw=n.read_bytes();assert sha256(raw).hexdigest()==h
 return json.loads(raw)
A=read(p.parent/'f441-replay'/'verify_F448_multi_symbolic_d6.json','23c873296c649a15293e058e2a2542bb103464f183724934db9ab5141dcaae80')['s']
E=read(p/'verify_F463_D948_integral_exterior_gauges.json','0ceca9e4ce1b8116f69e091970c01eb2c407fc75282afb224a4d9c370a2f07e8')
ctx=C.get(('t0','t1','t2','z1','z0','z2'),'lex');o=ctx.constant(1);zero=ctx.constant(0)
V=ctx.gens();OR=(0,)*6
def integral(q,i):
 M=[{tuple(k):Q(v,1<<sum(k))for k,v in a}for a in q]
 L=lcm(*(c.denominator for a in M for c in a.values()))
 g=gcd(*(int(c*L)for a in M for c in a.values()));assert g
 Z=[{k:int(c*L/g)for k,c in a.items()}for a in M]
 assert abs(Z[1].get(OR,0))==1, (i,Z)
 return [ctx.from_dict(z)for z in Z]
K=[[[integral(q,(s,a,i))for i,q in enumerate(leg)]for a,leg in enumerate(slot)]for s,slot in enumerate(A)]
X=[]
for a,f in enumerate(E):
 assert a==f['vertex']
 t=V[a];r=1+V[(4,3,5)[a]]
 P=[]
 for s in f['projectors']:
  B=[]
  for u in s:
   h=u['exponents']
   d=(1+t)**h[0]*(1+r*t)**h[1]*r**h[2]
   n=sum((c*t**k[0]*r**k[1]for k,c in u['num']),zero)
   assert int(d(*OR))==1
   B.append((n,d))
  P.append(B)
 X.append(P)
# Independent direct native verification, now over Z[t0,t1,t2,z0,z1,z2].
def exact(a,b):
 z=a//b
 assert z*b==a
 return z
def plcm(a,b):
 g=a.gcd(b)
 return exact(a*b,g)
D=o;T=[]
for j,s in enumerate(K+[list(q)for q in zip(*X)]):
 v=[];dd=o
 for leg in s:
  q=o
  for n,d in leg:q=plcm(q,d)
  v.append([exact(q,d)*n for n,d in leg]);dd*=q
 D=plcm(D,dd)
 T.append((dd,v,j<17))
assert abs(int(D(*OR)))==1
print('universal integer common denominator degree',D.total_degree(),'constant',D(*OR),flush=True)
T=[(exact(D,d),v,c)for d,v,c in T]
R={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
D961=read(p.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json','4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d')
Z={i for i,v in D961['full_integral_nonzero_residual']if v%2}
H=[[[int(n(*OR))%2 for n,d in leg]for leg in s]for s in K]
for h,(i,j,k)in enumerate(product(range(16),repeat=3),1):
 a,l=divmod(i,4);b,n=divmod(j,4);c,w=divmod(k,4)
 S=zero
 for d,v,core in T:
  u,z,q=(i,j,k)if core else (4*a+w,4*b+l,4*c+n)
  if v[0][u] and v[1][z] and v[2][q]:S+=d*v[0][u]*v[1][z]*v[2][q]
 assert S==(D if (i,j,k)in R else zero)
 assert sum(s[0][i]*s[1][j]*s[2][k]for s in H)%2==int(h-1 in Z)
 if h%1024==0:print('verified integer polynomial coefficients',h,flush=True)
def enc(A):return [[(list(map(int,k)),int(v))for k,v in a.to_dict().items()]for a in A]
(p/'verify_F465_integer_formal_D948_rank17.json').write_text(json.dumps(dict(checked=h,coefficients='Z[t0,t1,t2,z1,z0,z2] localized at unit constant denominators',s=[[[enc(q)for q in a]for a in s]for s in K],denominators_at_origin=dict(Counter(int(d(*OR))for s in K for a in s for n,d in a)),binary_constant=D961['binary_concise_axes']),separators=(',',':'))+'\n')
