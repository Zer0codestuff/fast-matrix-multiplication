"""Portable exact eight integral upper witnesses and common all-characteristic border target."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def readpin(name,pin):
 raw=(P/name).read_bytes()
 assert sha256(raw).hexdigest()==pin
 return json.loads(raw)
X=readpin('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')
D=readpin('verify-D994-DPS48-integral-residual-char0-border16.json','ab6195e7f614d629d83f684734739fd00b3e1366ea9b6c94a890bc1697a4552e')
B=readpin('verify-D961-DPS48-universal-binary-residual.json','4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d')
Z=json.loads((p.parent/'f429-replay/scout_F432_eight_integral_exceptional_cores.json').read_text())
N=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
I=tuple(product(range(16),repeat=3))
P=[a['slot_limits']for a in X['axes']]
def peval(f,r):return sum(Fraction(c)*r**i for i,c in enumerate(f))
def pm(a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):
   c[i+j]+=u*v
 return c
def val(w):
 return next((i for i,c in enumerate(w)if c),10**8)
def core_poly():
 N=[[[[int(v)for v in c]for c in t]for t in s]for s in D['core_polynomial_numerators']]
 assert len(N)==3 and all(len(s)==16 and all(len(t)==16 for t in s)for s in N)
 G=[list(map(int,t))for t in D['denominators']]
 H=pm(pm(*G[:2]),G[2]);l=val(H);h=H[l]
 assert l>0 and abs(h)&(abs(h)-1)==0
 w=[[0]*40 for _ in I]
 for j,t in enumerate(I):
  for k in range(16):
   A=[[N[z][k][i]for z,i in enumerate(t)]][0]
   Q=pm(pm(*A[:2]),A[2])
   assert len(Q)<=40
   for x,c in enumerate(Q):w[j][x]+=c
 assert all(not any(c[:l]) and c[l]%h==0 for c in w)
 L=[int(c[l]//h)for c in w]
 return L,l,h
LA,lv,lc=core_poly()
assert {i:v for i,v in enumerate(LA)if v}==dict(D['integral_constant_residual_nonzeros'])
AA=[]
R2={i:v%2 for i,v in B['full_integral_nonzero_residual']}
for row,t in zip(Z,product((1,-1),repeat=3)):
 assert tuple(row['slopes'])==t
 W=[[[peval(c,r)/peval(q['den'],r) for c in q['num']]for q in P[a]]for a,r in enumerate(t)]
 assert all(len(s)==16 and sum(s[5*j]for j in range(4))==1 and all(v.denominator==1 for v in s)for a in W for s in a)
 for a in range(3):
  for m in W[a]:
   assert all(m[4*i+k]*m[4*j+l]==m[4*i+l]*m[4*j+k]for i,j,k,l in product(range(4),repeat=4))
 R=[]
 for u,v,w in I:
  i,l=divmod(u,4); k,n=divmod(v,4); m,j=divmod(w,4)
  R.append(int((u,v,w)in N)-sum(int(W[0][q0][4*i+j]*W[1][q0][4*k+l]*W[2][q0][4*m+n])for q0 in range(32)))
 assert all(v%2==R2.get(j,0)for j,v in enumerate(R))
 assert {i:v for i,v in enumerate(R)if v}==dict(row['nonzero_residual'])
 if t==(1,-1,1):assert R==LA
 A=[tuple(tuple(int(v)for v in row)for row in s)for s in row['ambient_slots']]
 assert len(A)==17 and all(all(any(q)for q in a)for a in A)
 assert [sum(a[0][i]*a[1][j]*a[2][k]for a in A)for i,j,k in I]==R
 AA.append(dict(slopes=t,slots=A,nonzero_residual={i:v for i,v in enumerate(R)if v},max_abs_factor=max(abs(x)for s in A for a in s for x in a),checked=4096))
print('8 integer target witnesses, all 32768 coefficient checks; exact D994 1240-term support; core denominator leading',lc,'order',lv)
for s in AA:print(tuple(s['slopes']),len(s['nonzero_residual']),s['max_abs_factor'])
(p/'verify_F432_uniform_split17.json').write_text(json.dumps(dict(eight_ordinary_Z_rank_17=AA,universal_split_border_upper=16,universal_slope=[1,-1,1],odd_laurent_den_leader=lc,odd_valuation=lv),separators=(',',':'))+'\n')
