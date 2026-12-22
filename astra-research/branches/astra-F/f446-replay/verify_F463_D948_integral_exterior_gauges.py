"""Unit tests for all integral D948 exterior gauges, plus the 2-adic order at the matched-valuation chart."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from fractions import Fraction as Q
import json
from flint import fmpz_mpoly_ctx as C
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def read(n,h):
 b=(P/n).read_bytes();assert sha256(b).hexdigest()==h
 return json.loads(b)
D=read('verify-D948-DPS48-explicit-palette-torus.json','63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8')['per_vertex']
E=read('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')['axes']
ctx=C.get(('t','r'),'lex');o=ctx.constant(1);z=ctx.constant(0)
t,r=ctx.gens();x=1+t;y=1+r*t
def pp(f):
 b=z
 for m in f.replace(' ','').replace('-', '+-').split('+'):
  if not m:continue
  q=o*(-1 if m.startswith('-')else 1)
  for v in m.lstrip('-').split('*'):
   if v=='x':q*=x
   elif v=='y':q*=y
   elif v.startswith('x^'):q*=x**int(v[2:])
   elif v.startswith('y^'):q*=y**int(v[2:])
   else:q*=int(v)
  b+=q
 return b
def mm(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
def tr(A,B):return sum(A[4*i+j]*B[4*j+i]for i,j in product(range(4),repeat=2))
def br(X,Y):
 q=0
 for i,j in product(range(4),repeat=2):
  q|=(sum(((X>>(4*i+k))&1)*((Y>>(4*k+j))&1)for k in range(4))%2)<<(4*i+j)
 return q
def reduce_legal(n,d):
 units=[x,y,r]
 dn=d;k=0
 while True:
  q,rem=divmod(dn,t)
  if rem:break
  k+=1;dn=q
 q0,p0=divmod(n,t**k);assert not p0
 E0=[]
 for u in units:
  a=0
  while True:
   q,rem=divmod(dn,u)
   if rem:break
   a+=1;dn=q
  E0.append(a)
 assert dn==o or dn==-o
 return q0*int(dn(0,1)), E0, k
tests=[[(2,7),(0,16),(6,13),(1,18),(6,10),(2,30)],[(1,29),(2,12),(5,11),(0,18),(5,26),(1,30)],[(1,27),(2,25),(0,30),(4,13),(0,6),(1,5)]]
cmp=[(x,o),(o,x),(y,o),(o,y),(r,o),(o,r)]
Y=[]
for a,(s,f)in enumerate(zip(D,E)):
 A=[(pp(w['trace_denominator']),[pp(v)for v in w['outer_numerator']])for w in s['slot_projectors']]
 for (i,j),(n,d)in zip(tests[a],cmp):
  u,U=A[i];v,V=A[j];assert tr(U,V)*d==u*v*n
 B=sum(f['gauge_right_idempotent'],[])
 assert mm(B,B)==B
 G=[t*(i%5==0)+(1-t)*b for i,b in enumerate(B)]
 H=[o*(i%5==0)+(t-1)*b for i,b in enumerate(B)]
 assert mm(G,H)==[t*int(i%5==0)for i in range(16)]==mm(H,G)
 Z=[];C0=[]
 for d,v in A:
  d=d*t
  u=tp(v)if f['transpose_for_sparse']else v
  u=mm(mm(G,u),H)
  if f['transpose_for_sparse']:u=tp(u)
  C1=[]
  for n in u:
   q,h,k=reduce_legal(n,d)
   C1.append(dict(exponents=h,removed_t=k,num=[(list(map(int,u)),int(v))for u,v in q.to_dict().items()]))
  Z.append([int(reduce_legal(n,d)[0](0,1))for n in u])
  C0.append(C1)
 B0=[sum((v%2)<<i for i,v in enumerate(z))for z in Z]
 P={0};H0=[]
 def take(w,v):
  if v not in P:
   H0.append((w,v));P.update({v^u for u in list(P)})
 take((),0x8421)
 for j,b0 in enumerate(B0):take((j,),b0)
 for w,v in H0:
  if len(H0)==16:break
  for j,b0 in enumerate(B0):take(w+(j,),br(v,b0))
 assert len(H0)==16 and len(P)==65536
 print('vertex',a,'six invariant functions and 512 Laurent integral coefficient checks; full residue M4')
 Y.append(dict(vertex=a,pair_trace_tests=tests[a],projectors=C0,exceptional_01_integral=Z,residue_generating_words=[w for w,_ in H0]))
(p/'verify_F463_D948_integral_exterior_gauges.json').write_text(json.dumps(Y,separators=(',',':'))+'\n')
