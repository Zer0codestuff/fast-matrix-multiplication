"""Exact fixed-anchor Jacobian rank away from reciprocal/outer-base subvarieties."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations,permutations
from hashlib import sha256
from math import prod
from flint import fmpq as Qf,fmpq_mat as M,nmod_mat as NM
import json
p=Path(__file__).parent
P=p/'verify_F511_fully_moved_native_rational48.json';raw=P.read_bytes()
assert sha256(raw).hexdigest()=='48aae4b6c41b80a9091159c2376a3462195da5b890cf7a795280cfe999595908'
D=json.loads(raw);T=list(map(Q,D['palette']));S=[[[Q(v)for v in z]for z in u]for u in D['slots'][32:]]
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
G=globals().copy();G['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),G)
L,T0=G['maps'](T);axes=G['axes']
P0=[[Q(0)]*2 for _ in range(16)]
B=[]
for s in S:
 W=[[s[a][j]for j in axes[a]]for a in range(3)]
 x,y=[next((j,v)for j,v in enumerate(W[a])if v)for a in range(2)]
 B.append([[w/x[1]for w in W[0]],[w/y[1]for w in W[1]],[w*x[1]*y[1]for w in W[2]]])
 P0[len(B)-1]=[x[0],y[0]]
X=[[[sum(x*y for x,y in zip(r,s[a]))for r in L[a]]for a in range(3)]for s in B]
J=[(i,a,k)for i,a,k in product(range(16),range(3),range(8))if not(a<2 and k==P0[i][a])]
IX=list(product(range(8),repeat=3))
K0=[[Q(int(ix[a]==k))*prod(B[i][b][ix[b]]for b in range(3)if b!=a)for i,a,k in J]for ix in IX]
SS=[(s,(-1)**sum(s[i]>s[j]for i,j in combinations(range(3),2)))for s in permutations(range(3))]
K1=[];A=[]
for i,s in enumerate(X):
 for a,u in enumerate(s):
  r,c=next((r,c)for r,c in product(combinations(range(4),2),repeat=2)if u[4*r[0]+c[0]]*u[4*r[1]+c[1]]-u[4*r[0]+c[1]]*u[4*r[1]+c[0]])
  for j,k in product(range(4),repeat=2):
   if j in r or k in c:continue
   v=[[4*s+w for w in c+(k,)]for s in r+(j,)]
   assert not sum(c*prod(u[v[j][s[j]]]for j in range(3))for s,c in SS)
   A.append((i,a,v))
   K1.append([sum(c*L[a][v[k][s[k]]][j]*prod(u[v[g][s[g]]]for g in range(3)if g!=k)for s,c in SS for k in range(3)) if (l,b)==(i,a) else Q(0) for l,b,j in J])
X0=K0+K1
def fq(v):return Qf(v.numerator,v.denominator)
C=M([[fq(v)for v in r]for r in X0])
r=C.rank()
print('fixed-anchor generic rational sample exact rank',r,'columns',len(J),flush=True)
P=p/'verify_F519_generic_rational_four_fixed_core_tangent.json'
P.write_text(json.dumps(dict(palette=list(map(str,T)),exact_q_rank=r,normalized_variables=len(J),rank_constraints=len(K1),source_sha256=sha256(raw).hexdigest()),indent=2)+'\\n')
print(sha256(P.read_bytes()).hexdigest())
