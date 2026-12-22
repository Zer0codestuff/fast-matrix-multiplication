"""Full native rank17 identity over a three-independent diagonal parameter chart."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from hashlib import sha256
from math import lcm,gcd,prod
from collections import Counter
import json
from flint import fmpq, fmpq_mpoly_ctx
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def readpin(name,pin):
 raw=(P/name).read_bytes()
 assert sha256(raw).hexdigest()==pin
 return json.loads(raw)
A=readpin('verify-D948-DPS48-explicit-palette-torus.json','63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8')['per_vertex']
B=readpin('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')['axes']
Q=json.loads((p/'reconstruct_F440_three_diagonal_rational.json').read_text())
assert Q['issues'] in ([],[[0,2,'none modular']])
ctx=fmpq_mpoly_ctx.get(('u0','u1','u2'),'lex')
U=ctx.gens()
one=ctx.constant(1);zero=ctx.constant(0)
def parse(z):return ctx.from_dict({tuple(k):fmpq(v)for k,v in z})
C=[[[[parse(z)for z in q]for q in a]if a is not None else None for a in s]for s in Q['factors']]
def simplify(n,d):
 assert d
 if not n:return zero,one
 g=n.gcd(d);a=n//g;b=d//g
 assert a*g==n and b*g==d
 c=b.leading_coefficient()
 return a/c,b/c
def plcm(a,b):
 z=a*b;g=a.gcd(b);v=z//g
 assert v*g==z
 return v/v.leading_coefficient()
def pp(f,x):
 z=zero
 for m in f.replace(' ','').replace('-', '+-').split('+'):
  if not m:continue
  t=one*(1 if not m.startswith('-')else -1)
  for v in m.lstrip('-').split('*'):
   if v=='x'or v=='y':t*=x
   elif v.startswith(('x^','y^')):t*=x**int(v[2:])
   else:t*=fmpq(v)
  z+=t
 return z
def mat(A,B):return [sum((A[4*i+k]*B[4*k+j]for k in range(4)),zero)for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
E=[]
for j in range(3):
 t=2*U[j];x=1+t
 B0=sum(B[j]['gauge_right_idempotent'],[])
 G=[t*(i%5==0)+(1-t)*b for i,b in enumerate(B0)]
 H=[one*(i%5==0)+(t-1)*b for i,b in enumerate(B0)]
 L=[]
 for s in A[j]['slot_projectors']:
  D=t*pp(s['trace_denominator'],x)
  N=[pp(v,x)for v in s['outer_numerator']]
  if B[j]['transpose_for_sparse']:N=tp(N)
  N=mat(mat(G,N),H)
  if B[j]['transpose_for_sparse']:N=tp(N)
  L.append([simplify(v,D)for v in N])
 E.append(L)
def pmul(a,b):
 return simplify(a[0]*b[0],a[1]*b[1])
def padd(a,b,k=1):
 return simplify(a[0]*b[1]+k*b[0]*a[1],a[1]*b[1])
if C[0][2] is None:
 def score(q):
  return q[0].total_degree()+q[1].total_degree()+len(q[0].to_dict())+len(q[1].to_dict())
 i0=min((i for i in range(16)if C[0][0][i][0]),key=lambda i:score(C[0][0][i]))
 j0=min((j for j in range(16)if C[0][1][j][0]),key=lambda j:score(C[0][1][j]))
 i,l=divmod(i0,4);j,n=divmod(j0,4)
 pivot=pmul(C[0][0][i0],C[0][1][j0])
 A0=[]
 N0=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
 for k0 in range(16):
  k,h=divmod(k0,4)
  W=(ctx.constant(int((i0,j0,k0)in N0)),one)
  for q in range(32):
   W=padd(W,pmul(pmul(E[0][q][4*i+h],E[1][q][4*j+l]),E[2][q][4*k+n]),-1)
  for cs in C[1:]:
   W=padd(W,pmul(pmul(cs[0][i0],cs[1][j0]),cs[2][k0]),-1)
  A0.append(pmul(W,pivot[::-1]))
 C[0][2]=A0
 print('reconstructed the lone missing factor by literal rank-one slice quotient', (i0,j0),flush=True)
# Local common denominators per term, enlarge once to a global denominator.
D=one;Terms=[]
for j,s in enumerate(C+[list(s)for s in zip(*E)]):
 d=one;v=[]
 for leg in s:
  q=one
  for a,b in leg:q=plcm(q,b)
  v.append([(q//b)*a for a,b in leg])
  d*=q
 D=plcm(D,d)
 Terms.append((d,v,j<17))
print('global denominator degree',D.total_degree(),flush=True)
Terms=[(D//d,v,c)for d,v,c in Terms]
Target=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
tested=0
for i,j,k in product(range(16),repeat=3):
 x,l=divmod(i,4); y,n=divmod(j,4); z,h=divmod(k,4)
 out=zero
 for d,v,c in Terms:
  a,b,s=(i,j,k) if c else (4*x+h,4*y+l,4*z+n)
  if v[0][a] and v[1][b] and v[2][s]:out+=d*v[0][a]*v[1][b]*v[2][s]
 assert out==(D if (i,j,k)in Target else zero),(i,j,k)
 tested+=1
 if tested%1024==0:print('full polynomial coefficients',tested,flush=True)
def integer_pair(a,b):
 N={tuple(map(int,k)):Fraction(str(v))for k,v in a.to_dict().items()}
 D={tuple(map(int,k)):Fraction(str(v))for k,v in b.to_dict().items()}
 d=lcm(*(x.denominator for x in list(N.values())+list(D.values())))
 g=gcd(*(int(v*d)for v in list(N.values())+list(D.values())))
 return [{k:int(v*d/g)for k,v in q.items()}for q in (N,D)]
def ev_mons(q,x):return sum(u*prod(v**k for v,k in zip(x,h))for h,u in q.items())
Atoms=[[[integer_pair(a,b)for a,b in leg]for leg in s]for s in C]
bad=[]
for j,s in enumerate(Atoms):
 for a,leg in enumerate(s):
  for i,q in enumerate(leg):
   Z0=[x for x in product((0,1),repeat=3)if not ev_mons(q[1],x)%2]
   if Z0:bad.append([j,a,i,Z0])
print('isolated integer numerator/denom pairs with parity-obstructed denominator',len(bad),bad[:8],flush=True)
def enc(A):return [[[[(h,v)for h,v in sorted(g.items())]for g in q]for q in a]for a in A]
(p/'verify_F440_independent_diagonal_symbolic.json').write_text(json.dumps(dict(checked=tested,degree=int(D.total_degree()),s=[enc(s)for s in Atoms],bad_den=bad),separators=(',',':'))+'\n')
