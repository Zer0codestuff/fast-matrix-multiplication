"""Exact pair-trace functions of physical exterior incidence palettes (two parameters)."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from hashlib import sha256
import json
from flint import fmpq as Q,fmpq_mpoly_ctx as C
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D948-DPS48-explicit-palette-torus.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8'
D=json.loads(raw)['per_vertex']
ctx=C.get(('a','b'),'lex');o=ctx.constant(1);z=ctx.constant(0)
a,b=ctx.gens();x=1+a;y=1+b
def pp(f):
 t=z
 for m in f.replace(' ','').replace('-', '+-').split('+'):
  if not m:continue
  q=o*(-1 if m.startswith('-')else 1)
  for v in m.lstrip('-').split('*'):
   if v=='x':q*=x
   elif v=='y':q*=y
   elif v.startswith('x^'):q*=x**int(v[2:])
   elif v.startswith('y^'):q*=y**int(v[2:])
   else:q*=Q(v)
  t+=q
 return t
def tr(A,B):return sum((A[4*i+j]*B[4*j+i]for i,j in product(range(4),repeat=2)),z)
def fr(q,d):
 g=q.gcd(d);N=q//g;D=d//g
 assert N*g==q and D*g==d
 u=D.leading_coefficient()
 return N/u,D/u
Y=[]
for t,s in enumerate(D):
 A=[(pp(w['trace_denominator']),[pp(v)for v in w['outer_numerator']])for w in s['slot_projectors']]
 J={}
 for i,j in combinations(range(32),2):
  d,U=A[i];e,V=A[j];r0=tr(U,V)
  if not r0:continue
  n,r=fr(r0,d*e)
  key=str(n)+' / '+str(r)
  J.setdefault(key,[]).append((i,j))
 print(t,len(J))
 for u,S in J.items():print(u,S[0],len(S))
 Y.append(J)
(p/'scout_F463_D948_vertex_pair_trace_invariants.json').write_text(json.dumps(Y,indent=2)+'\n')
