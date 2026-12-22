"""Balanced physical cyclic trace words detect local depth, not abstract rank."""
from pathlib import Path
from itertools import permutations, product, combinations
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
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def tr(A):return sum(A[i]for i in range(0,16,5))
Y=[]
for t in [(-1,-1,-1),(-1,1,-1),(3,1,3),(5,1,5),(3,1,5),(-1,3,-1),(5,3,7)]:
 R=[[[val(a,t)for a in x]for x in r]for r in D]
 depth=[sum(min(v2(u)for u in a)for a in r)for r in R]
 P=[[lcm(*(u.denominator for u in v))for v in s]for s in R]
 G=[[[int(u*x)for u in a]for a,x in zip(s,z)]for s,z in zip(R,P)]
 def product3(i,j,k):return mat(mat(G[i][0],G[j][1]),G[k][2])
 def contr(i,j,k):
  return Q(tr(mat(product3(i[0],j[0],k[0]),product3(i[1],j[1],k[1]))),
    prod(P[u][a]for ix in zip(i,j,k)for a,u in enumerate(ix)))
 Z=[]
 for E in (0,1,2):
  W=[]
  for i in combinations(range(48),2):
   if sum(v>=32 for v in i)!=E:continue
   for j in permutations(i):
    for k in permutations(i):
     v=contr(i,j,k)
     if v:W.append((v2(v),i,j,k,str(v)))
  U=min(W)
  print(t,'num_core',E,'literal_v2_min',U,flush=True)
  Z.append(U)
 Y.append(dict(t=t,visible_whole_atom_valuations=dict(Counter(depth)),contractions=Z))
(p/'scout_F447_six_cycle_depth.json').write_text(json.dumps(Y,indent=2)+'\n')
