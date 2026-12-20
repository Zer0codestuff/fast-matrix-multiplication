"""Count exact exterior free-factor dependencies which any unrestricted helper thaw must satisfy."""
import json,itertools,collections,glob
from fractions import Fraction
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def bas(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rem(x,B):
 for i,v in sorted(B.items(),reverse=True):
  if x>>i&1:x^=v
 return x
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
L=[]
for b in range(4):
 for a in range(3):
  Z='uvw'[a];B=bas(map(bt,loc(b)[a]));H=set(Q['cores'][b]['slots'])
  P0=collections.defaultdict(list)
  for i,V in enumerate(O[Z]):
   if i not in H:P0[rem(bt(V),B)].append(i)
  assert 0 not in P0
  pairs=[list(x)for group in P0.values()for x in itertools.combinations(group,2)]
  triples=[]
  for u,v in itertools.combinations(P0,2):
   w=u^v
   if w not in P0 or w<max(u,v):continue
   triples.extend(list(sorted(y))for y in itertools.product(P0[u],P0[v],P0[w]))
  p=f'FMM-A710-global-separable-retraction-block{b}-axis{a}-slack0-seed2.json'
  sep=json.load(open(p))['status']=='satisfiable'
  print(b,a,'separator',sep,'nonzero classes',len(P0),'dependent pairs',len(pairs),'simple 3-circuits',len(triples),flush=True)
  L.append(dict(block=b,axis=a,known_binary_global_separator=sep,protected_single_helpers=298 if sep else 0,
    independent_pairs=298*297//2-len(pairs),dependent_pairs=pairs,simple_three_circuits=triples,
    quotient_groups={str(z):v for z,v in P0.items()}))
with open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
