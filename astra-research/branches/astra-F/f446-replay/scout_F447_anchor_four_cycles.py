"""One core + three integral anchor contractions, found exactly with integer mantissas."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod,lcm
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_text())['slot_factors']
def v2(v):
 if not v:return 10000
 a,b=abs(v.numerator),v.denominator
 return (a&-a).bit_length()-(b&-b).bit_length()
def val(a,t):
 e,M=a
 return Q(sum(v*prod(x**n for x,n in zip(t,g))for g,v in M),
          prod(x**n for x,n in zip([q for u in t for q in (u,u-1)],e)))
def dot(A,B,C):
 return sum(A[4*i+j]*B[4*j+k]*C[4*k+i]for i,j,k in product(range(4),repeat=3))
Y=[]
for t in [(-1,-1,-1),(-1,1,-1),(3,1,3),(5,1,5),(3,1,5),(-1,3,-1),(5,3,7)]:
 R=[[[val(a,t)for a in x]for x in r]for r in D]
 depth=[sum(min(v2(u)for u in a)for a in r)for r in R]
 P=[[lcm(*(u.denominator for u in v))for v in s]for s in R]
 G=[[[int(u*x)for u in a]for a,x in zip(s,z)]for s,z in zip(R,P)]
 def tr(i,j,k):return Q(dot(G[i][0],G[j][1],G[k][2]),P[i][0]*P[j][1]*P[k][2])
 A=list(range(32))
 H={(i,j,k):tr(i,j,k)for i,j,k in product(A,repeat=3)}
 Z=[]
 for x in range(32,48):
  AA=[(u,tr(x,u,u))for u in A];BB=[(u,tr(u,x,u))for u in A];CC=[(u,tr(u,u,x))for u in A]
  W=[]
  for a,h in AA:
   if not h:continue
   for b,j in BB:
    if not j:continue
    for c,k in CC:
     if not k or not H[a,b,c]:continue
     v=h*j*k*H[a,b,c]
     W.append((v2(v),x,a,b,c,str(v)))
  m=min(W)if W else None
  Z.append(m)
 print(t,'seen',Counter(depth), 'best contractions',Counter(z[0]for z in Z if z is not None),flush=True)
 for z in Z:
  if z and z[0]==min(q[0]for q in Z if q):print(z,flush=True);break
 Y.append(dict(t=t,visible_whole_atom_valuations=dict(Counter(depth)),contractions=Z))
(p/'scout_F447_anchor_four_cycles.json').write_text(json.dumps(Y,indent=2)+'\n')
