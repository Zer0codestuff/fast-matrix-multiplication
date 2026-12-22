"""One-variable nondegenerate core family, exact Laurent/rational coefficient check."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from fractions import Fraction as Q
from collections import Counter
from math import gcd,lcm,prod
import json
p=Path(__file__).parent
bf=p.parent/'f434-replay'/'verify_F434_alt_63_optimized_curve.py'
V=globals().copy();V['__file__']=str(bf)
helper=bf.read_text()
a=helper.index('def trim(');b=helper.index('OUT=[]')
exec(compile(helper[a:b],str(bf),'exec'),V)
trim,plus,mul,div,pgcd,plcm,ev,inter,roots,order=[V[k]for k in ('trim','plus','mul','div','pgcd','plcm','ev','inter','roots','order')]
D= json.loads((p/'scout_F436_balanced_diagonal.json').read_text())
D=[z for z in D if z['r']==[1,1,1]]
g=json.loads((p/'scout_F436_diagonal_modular_degree.json').read_text())
X=[z['u']for z in D];assert len(X)==19
S=[[[inter(X,[Q(w['W'][i][a][v])for w in D],*g[i][a][v])for v in range(16)]for a in range(3)]for i in range(17)]
Pdataset=p.parent.parent/'astra-D'/'verify-D948-DPS48-explicit-palette-torus.json'
Pd=Pdataset.read_bytes()
assert sha256(Pd).hexdigest()=='63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8'
P=json.loads(Pd)['per_vertex']
D0=p.parent.parent/'astra-D'/'verify-D956-DPS48-exterior-exceptional-divisor.json'
raw=D0.read_bytes()
assert sha256(raw).hexdigest()=='8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458'
G=json.loads(raw)['axes']
def power(a,k):
 z=(Q(1),)
 for _ in range(k):z=mul(z,a)
 return z
def poly(s):
 z=()
 for t in (s.replace(' ','').replace('-', '+-')).split('+'):
  if not t:continue
  if t in ('-1','1','0'):z=plus(z,(Q(t),));continue
  sg=-1 if t.startswith('-')else 1
  t=t.lstrip('-');q=(Q(sg),)
  for v in t.split('*'):
   if v in ('x','y'):q=mul(q,(Q(1),Q(2)))
   elif v.startswith(('x^','y^')):q=mul(q,power((Q(1),Q(2)),int(v[2:])))
   else:q=mul(q,(Q(v),))
  z=plus(z,q)
 return z
def pp(A):
 s=()
 for u in A:s=plus(s,u)
 return s
def mat(A,B):return [pp(mul(A[4*i+k],B[4*k+j])for k in range(4))for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
def simplify(a,b):
 if not a:return (), (Q(1),)
 q=pgcd(a,b);a,r=div(a,q);assert not r
 b,r=div(b,q);assert not r
 return tuple(v/b[-1]for v in a),tuple(v/b[-1]for v in b)
A=[]
for v in range(3):
 H0=G[v]
 B=sum(H0['gauge_right_idempotent'],[])
 U=[trim((Q(b),Q(2*((i%5==0)-b))))for i,b in enumerate(B)]
 V0=[trim((Q((i%5==0)-b),Q(2*b)))for i,b in enumerate(B)]
 L=[]
 for s in P[v]['slot_projectors']:
  D=mul(poly(s['trace_denominator']),(Q(0),Q(2)))
  N=[poly(v)for v in s['outer_numerator']]
  if H0['transpose_for_sparse']:N=tp(N)
  N=mat(mat(U,N),V0)
  if H0['transpose_for_sparse']:N=tp(N)
  C=[simplify(x,D)for x in N]
  assert all(q and q[0]for a,q in C)
  L.append(C)
 A.append(L)
def common(Trip):
 F=[];C=[]
 for v in range(3):
  d=(Q(1),)
  for s in Trip[v]:
   for a,b in s:d=plcm(d,b)
  F.append(d)
  C.append([[mul(a,div(d,b)[0])for a,b in s]for s in Trip[v]])
 return C,mul(mul(*F[:2]),F[2])
W,Dcore=common([[s[j]for s in S]for j in range(3)])
V,Dext=common(A)
E=mul(Dcore,Dext)
N=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
for i,j,k in product(range(16),repeat=3):
 x,l=divmod(i,4); y,n=divmod(j,4); z,h=divmod(k,4)
 Z0=pp(mul(mul(V[0][q][4*x+h],V[1][q][4*y+l]),V[2][q][4*z+n])for q in range(32))
 Z1=pp(mul(mul(W[0][q][i],W[1][q][j]),W[2][q][k])for q in range(17))
 assert plus(mul(Z0,Dcore),mul(Z1,Dext))==(E if (i,j,k)in N else ())

def prim(a,b):
 l=lcm(*(v.denominator for v in (a+b)))
 U=[int(v*l)for v in (a+b)]
 g=gcd(*U)
 return tuple(v//g for v in U[:len(a)]),tuple(v//g for v in U[len(a):])
def dv(f):
 a,b=f
 U,V=prim(a,b)
 return [tuple(U),tuple(V)]
def content(s):
 a=(Q(1),);b=(Q(1),)
 for v in s:
  d=(Q(1),)
  for n,m in v:d=plcm(d,m)
  G=()
  for n,m in v:
   f,g=div(d,m);assert not g
   G=pgcd(G,mul(f,n))
  a=mul(a,G);b=mul(b,d)
 return simplify(a,b)

W0=[[[dv(s)for s in a]for a in t]for t in S]
poles={z[1]for s in W0 for a in s for z in a}
assert all(b[0]%2 and sum(b)%2 for b in poles)
print('4096 diagonal exact rational Laurent identities; degrees',len(Dext)-1,len(Dcore)-1,'distinct odd-at-all-2-adic-polynomials',len(poles),flush=True)
cs=[]
for j,s in enumerate(S):
 d=content(s)
 print(j,'tensor primitive scalar numerator and denominator degrees',list(map(lambda x:len(x)-1,d)),flush=True)
 cs.append(d)
(p/'verify_F436_balanced_diagonal_17.json').write_text(json.dumps(dict(gauge='63 free coordinate',balanced='each x_a=y_a=1+2u',primitive_integer_factor_pairs=W0,odd_poles=sorted(poles),check=4096,whole_contents=cs),default=str,separators=(',',':'))+'\n')
