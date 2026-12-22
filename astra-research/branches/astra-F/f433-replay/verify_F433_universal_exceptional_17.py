"""Reconstruct local Laurent factors, then prove full identity in the exact Laurent polynomial ring."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,lcm,prod
from hashlib import sha256
from collections import Counter
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D956-DPS48-exterior-exceptional-divisor.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458'
D=json.loads(raw)
X=[d['slot_limits'] for d in D['axes']]
F=json.loads((p.parent/'f432-replay/scout_F433_rational_slope_family.json').read_text())
Y={tuple(s['slopes']):s['ambient_slots']for s in F}
grid=(1,-1,3)
E=(-1,0,1)
grid3=list(product(grid,repeat=3))
mons=list(product(E,repeat=3))
assert set(Y)==set(grid3)
def invert(M):
 n=len(M)
 Z=[list(map(Q,v))+[Q(i==j)for j in range(n)]for i,v in enumerate(M)]
 for j in range(n):
  t=next(i for i in range(j,n)if Z[i][j]);Z[t],Z[j]=Z[j],Z[t]
  d=Z[j][j];Z[j]=[z/d for z in Z[j]]
  for i in range(n):
   if i!=j:
    d=Z[i][j];Z[i]=[x-d*y for x,y in zip(Z[i],Z[j])]
 return [v[n:]for v in Z]
V=invert([[Q(t)**e for e in E]for t in grid])
G=[[prod(V[i][j]for i,j in zip(I,J))for J in product(range(3),repeat=3)]for I in product(range(3),repeat=3)]
L=[]
for t in range(17):
 A=[]
 for a in range(3):
  B=[]
  for i in range(16):
   A0=[Q(Y[x][t][a][i])for x in grid3]
   C0=[sum(x*y for x,y in zip(g,A0))for g in G]
   C={e:v for e,v in zip(mons,C0)if v}
   assert all(sum(v*prod(Q(t)**k for t,k in zip(x,e))for e,v in C.items())==u for x,u in zip(grid3,A0))
   B.append(C)
  A.append(B)
 L.append(A)
def prim(s):
 A=[];w=Q(1)
 for a in s:
  z=[v for f in a for v in f.values()]
  assert z
  l=lcm(*(v.denominator for v in z));g=gcd(*(int(v*l)for v in z))
  w*=Q(g,l)
  A.append([{h:int(v*Q(l,g))for h,v in f.items()}for f in a])
 if w.denominator!=1:return None
 A[0]=[{h:int(v*w)for h,v in f.items()}for f in A[0]]
 return A
rawcoeffs=Counter(v.denominator for s in L for a in s for q in a for v in q.values())
print('raw Laurent coefficient denominators',rawcoeffs,flush=True)
B=[prim(s)for s in L]
E0=[(1,0,0),(0,1,0),(0,0,1)]
U=[[[{tuple((k-o)*z for z in E0[a]):Q(v)/Q(d) for k,v in enumerate(q)if Q(v)}
     for q in s['num']]
    for s in X[a] for qD in [[(k,v)for k,v in enumerate(s['den'])if Q(v)]] if len(qD)==1
    for o,d in qD]
   for a in range(3)]
assert all(len(u)==32 for u in U)
def mult(A,B):
 Q0={}
 for e,v in A.items():
  for f,w in B.items():
   h=tuple(x+y for x,y in zip(e,f));Q0[h]=Q0.get(h,0)+v*w
 return {h:v for h,v in Q0.items()if v}
def add(A,B,c=1):
 for h,v in B.items():A[h]=A.get(h,0)+c*v
N=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
pool=L if any(z is None for z in B) else B
fails=0;bad=None
for i,j,k in product(range(16),repeat=3):
 x,l=divmod(i,4); y,n=divmod(j,4); z,h=divmod(k,4)
 P0={(0,0,0):-int((i,j,k)in N)}
 for q in range(32):
  add(P0,mult(mult(U[0][q][4*x+h],U[1][q][4*y+l]),U[2][q][4*z+n]))
 for v in pool:
  add(P0,mult(mult(v[0][i],v[1][j]),v[2][k]))
 zz={h:v for h,v in P0.items()if v}
 if zz:
  fails+=1
  if bad is None:bad=[(i,j,k),[(h,str(v))for h,v in zz.items()]]
print('failed Laurent identities',fails,'first',bad)
local={}
for i,s in enumerate(pool):
 for a,f in enumerate(s):
  h=(a+2)%3
  nz=[e for q in f for e in q]
  if all(e[h]==0 for e in nz):local.setdefault(a,[]).append(i)
print('factors living on their two incident variables', {a:len(v)for a,v in local.items()},'primitive integral slots',sum(v is not None for v in B))
out=dict(interpolation_grid=grid, failed=fails, first_failure=bad,integ=sum(v is not None for v in B),local=local,slots=[[[[(h,str(v))for h,v in sorted(f.items())]for f in a]for a in s]for s in pool])
(p/'verify_F433_universal_exceptional_17.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
