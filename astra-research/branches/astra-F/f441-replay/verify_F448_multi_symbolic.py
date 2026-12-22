"""Full native rank17 identity over a three-independent diagonal parameter chart."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from hashlib import sha256
from math import lcm,gcd,prod
from collections import Counter
import json,sys
from flint import fmpq, fmpq_mpoly_ctx
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def readpin(name,pin):
 raw=(P/name).read_bytes()
 assert sha256(raw).hexdigest()==pin
 return json.loads(raw)
A=readpin('verify-D948-DPS48-explicit-palette-torus.json','63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8')['per_vertex']
B=readpin('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')['axes']
dim=int(sys.argv[1])if len(sys.argv)>1 else 5
Q=json.loads((p/f'reconstruct_F446_multi_d{dim}_rational.json').read_text())
assert all(v[1]==2 for v in Q['issues']),Q['issues']
ctx=fmpq_mpoly_ctx.get(('u0','u1','u2','v1','v0','v2')[:dim],'lex')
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
 t=2*U[j];x=1+t;ind=(4,3,5)[j];y=1+t*(1+2*U[ind])if ind<dim else x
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
M=[j for j,s in enumerate(C)if s[2] is None]
def score(q):
 return q[0].total_degree()+q[1].total_degree()+len(q[0].to_dict())+len(q[1].to_dict())if q[0]else 0
def datum(q,x):
 z=[Fraction(str(f(*x)))for f in q]
 if not z[1]:return None
 p=z[0]/z[1]
 if p.denominator%2!=1:return None
 return p.numerator%2
P0=(0,)*dim
U0=[]
for i0,j0 in product(range(16),repeat=2):
 A0=[pmul(C[a][0][i0],C[a][1][j0])for a in M]
 V=tuple(datum(v,P0)for v in A0)
 if any(z is None for z in V)or not any(V):continue
 U0.append((sum(map(score,A0)),(i0,j0),A0,sum(v<<j for j,v in enumerate(V))))
D0=[];B0=[];piv={}
for _,a,e,v in sorted(U0,key=lambda z:z[:2]):
 while v:
  h=(v&-v).bit_length()-1
  if h not in piv:
   piv[h]=v;D0.append(a);B0.append(e[:]);break
  v^=piv[h]
 if len(piv)==len(M):break
assert len(piv)==len(M)
print('unit determinant pivots',D0,'for',M,flush=True)
N0=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
def R(a,k0):
 i0,j0=a;i,l=divmod(i0,4);j,n=divmod(j0,4);k,h=divmod(k0,4)
 W=(ctx.constant(int((i0,j0,k0)in N0)),one)
 for q in range(32):
  W=padd(W,pmul(pmul(E[0][q][4*i+h],E[1][q][4*j+l]),E[2][q][4*k+n]),-1)
 for cs in C:
  if cs[2] is not None:W=padd(W,pmul(pmul(cs[0][i0],cs[1][j0]),cs[2][k0]),-1)
 return W
K=len(M)
if K:
 # Eliminate a small square rational system symbolically, tracking only simple pivots.
 B=[[q for q in r]+[(one if i==j else zero,one)for j in range(K)]for i,r in enumerate(B0)]
 CC=list(range(K))
 for i in range(K):
  _,j,k=min((score(B[j][k]),j,k)for j in range(i,K)for k in range(i,K)if B[j][k][0])
  B[i],B[j]=B[j],B[i]
  for r in B:r[i],r[k]=r[k],r[i]
  CC[i],CC[k]=CC[k],CC[i]
  inv_pivot=B[i][i][::-1]
  B[i]=[pmul(x,inv_pivot)for x in B[i]]
  for j in range(K):
   if j==i:continue
   a=B[j][i]
   if a[0]:B[j]=[padd(x,pmul(a,y),-1)for x,y in zip(B[j],B[i])]
  print('inverse step',i,'max polynomial degree',max(max(x[0].total_degree(),x[1].total_degree())for r in B for x in r),flush=True)
 for i in range(K):
  for j in range(K):
   assert B[i][j]==(one if i==j else zero,one)
 Z=[[]for j in range(K)]
 for k0 in range(16):
  v=[R(a,k0)for a in D0]
  for i,q in enumerate(CC):
   W=(zero,one)
   for a,b in zip(B[i][K:],v):
    if a[0]and b[0]:W=padd(W,pmul(a,b))
   Z[q].append(W)
  print('solved third leg',k0,flush=True)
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
for u in product((0,1),repeat=dim):
 cs,ex=point(Atoms,u),point(EP,u)
 assert all(all(any(leg)for leg in s)for s in cs)
 for i,j,k in product(range(16),repeat=3):
  x,l=divmod(i,4); y,n=divmod(j,4); z,h=divmod(k,4)
  a=sum(s[0][i]*s[1][j]*s[2][k]for s in cs)%2
  b=sum(c[4*x+h]*v[4*y+l]*w[4*z+n]for c,v,w in zip(*ex))%2
  assert a==((256*i+16*j+k)in T2)
  assert a^b==((i,j,k)in Target)
print('all parity evaluations; full native binary tensor coefficients + exterior verification',flush=True)
def enc(A):return [[[[(h,v)for h,v in sorted(g.items())]for g in q]for q in a]for a in A]
(p/f'verify_F448_multi_symbolic_d{dim}.json').write_text(json.dumps(dict(checked=tested,degree=int(D.total_degree()),s=[enc(s)for s in Atoms],bad_den=[],binary_checked=(2**dim)*4096,pivot=D0),separators=(',',':'))+'\n')
