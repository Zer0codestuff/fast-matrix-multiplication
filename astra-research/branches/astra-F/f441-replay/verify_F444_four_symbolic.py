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
Q=json.loads((p/'reconstruct_F441_four_rational.json').read_text())
assert Q['issues']==[[0,2,'none modular'],[7,2,'none modular']]
ctx=fmpq_mpoly_ctx.get(('u0','u1','u2','v1'),'lex')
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
def pp(f,x,y):
 z=zero
 for m in f.replace(' ','').replace('-', '+-').split('+'):
  if not m:continue
  t=one*(1 if not m.startswith('-')else -1)
  for v in m.lstrip('-').split('*'):
   if v=='x':t*=x
   elif v=='y':t*=y
   elif v.startswith('x^'):t*=x**int(v[2:])
   elif v.startswith('y^'):t*=y**int(v[2:])
   else:t*=fmpq(v)
  z+=t
 return z
def mat(A,B):return [sum((A[4*i+k]*B[4*k+j]for k in range(4)),zero)for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
E=[]
for j in range(3):
 t=2*U[j];x=1+t;y=1+t*(1+2*U[3])if j==1 else x
 B0=sum(B[j]['gauge_right_idempotent'],[])
 G=[t*(i%5==0)+(1-t)*b for i,b in enumerate(B0)]
 H=[one*(i%5==0)+(t-1)*b for i,b in enumerate(B0)]
 L=[]
 for s in A[j]['slot_projectors']:
  D=t*pp(s['trace_denominator'],x,y)
  N=[pp(v,x,y)for v in s['outer_numerator']]
  if B[j]['transpose_for_sparse']:N=tp(N)
  N=mat(mat(G,N),H)
  if B[j]['transpose_for_sparse']:N=tp(N)
  L.append([simplify(v,D)for v in N])
 E.append(L)
def pmul(a,b):
 return simplify(a[0]*b[0],a[1]*b[1])
def padd(a,b,k=1):
 return simplify(a[0]*b[1]+k*b[0]*a[1],a[1]*b[1])
M=(0,7)
def score(q):
 return q[0].total_degree()+q[1].total_degree()+len(q[0].to_dict())+len(q[1].to_dict())
def datum(q,x):
 z=[Fraction(str(f(*x)))for f in q]
 if not z[1]:return None
 p=z[0]/z[1]
 if p.denominator%2!=1:return None
 return p.numerator%2
P0=list(product((0,1),repeat=4))
U0=[]
for i0,j0 in product(range(16),repeat=2):
 A0=[pmul(C[a][0][i0],C[a][1][j0])for a in M]
 V=[tuple(datum(v,u)for v in A0)for u in P0]
 if any(None in v for v in V)or not all(any(v)for v in V):continue
 U0.append((tuple([i0,j0]),A0,V))
D0=[]
for k,(a,e,T)in enumerate(U0):
 for b,f,R in U0[k+1:]:
  if not all(((x*v+u*y)%2)for (x,y),(u,v)in zip(T,R)):continue
  D0.append((sum(map(score,e+f)),a,b,e,f))
_,a,b,e,f=min(D0,key=lambda z:z[:3])
D=padd(pmul(e[0],f[1]),pmul(e[1],f[0]),-1)
print('unit determinant pivots',a,b,D[0].total_degree(),D[1].total_degree(),flush=True)
N0=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
def R(a,k0):
 i0,j0=a;i,l=divmod(i0,4);j,n=divmod(j0,4);k,h=divmod(k0,4)
 W=(ctx.constant(int((i0,j0,k0)in N0)),one)
 for q in range(32):
  W=padd(W,pmul(pmul(E[0][q][4*i+h],E[1][q][4*j+l]),E[2][q][4*k+n]),-1)
 for cs in C:
  if cs[2] is not None:W=padd(W,pmul(pmul(cs[0][i0],cs[1][j0]),cs[2][k0]),-1)
 return W
Z=[[],[]]
for k0 in range(16):
 v,w=R(a,k0),R(b,k0)
 Z[0].append(pmul(padd(pmul(v,f[1]),pmul(w,e[1]),-1),D[::-1]))
 Z[1].append(pmul(padd(pmul(w,e[0]),pmul(v,f[0]),-1),D[::-1]))
for k,z in zip(M,Z):C[k][2]=z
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
EP=[[[integer_pair(a,b)for a,b in leg]for leg in s]for s in E]
A961=readpin('verify-D961-DPS48-universal-binary-residual.json','4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d')
T2={j for j,v in A961['full_integral_nonzero_residual']if v%2}
assert len(T2)==1068
def point(Z,u):
 out=[]
 for s in Z:
  B=[]
  for leg in s:
   L=[]
   for n,d in leg:
    assert ev_mons(d,u)%2==1
    L.append(ev_mons(n,u)%2)
   B.append(L)
  out.append(B)
 return out
for u in product((0,1),repeat=4):
 cs,ex=point(Atoms,u),point(EP,u)
 assert all(all(any(leg)for leg in s)for s in cs)
 for i,j,k in product(range(16),repeat=3):
  x,l=divmod(i,4); y,n=divmod(j,4); z,h=divmod(k,4)
  a=sum(s[0][i]*s[1][j]*s[2][k]for s in cs)%2
  b=sum(c[4*x+h]*v[4*y+l]*w[4*z+n]for c,v,w in zip(*ex))%2
  assert a==((256*i+16*j+k)in T2)
  assert a^b==((i,j,k)in Target)
print('all sixteen parity evaluations, 65536 native binary tensor coefficients plus exterior verification',flush=True)
def enc(A):return [[[[(h,v)for h,v in sorted(g.items())]for g in q]for q in a]for a in A]
(p/'verify_F444_four_symbolic.json').write_text(json.dumps(dict(checked=tested,degree=int(D.total_degree()),s=[enc(s)for s in Atoms],bad_den=[],binary_checked=16*4096,pivot=[list(v)for v in min(D0,key=lambda z:z[:3])[1:3]]),separators=(',',':'))+'\n')
