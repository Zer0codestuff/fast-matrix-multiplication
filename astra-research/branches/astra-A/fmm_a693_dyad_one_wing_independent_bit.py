"""Independent direct span certificates over F2: no quotient arithmetic from A692."""
from itertools import product
from fractions import Fraction
import json
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
D=[49,63,63]
def add(x,R):
 while x:
  i=x.bit_length()-1
  if i not in R:R[i]=x;return 1
  x^=R[i]
 return 0
def supp(V):return [i for i,v in enumerate(V)if v%2]
def embed(X,Y,d):return sum(1<<(i*d+j)for i,j in product(X,Y))
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return list(map(lambda x:list(map(supp,x)),(W,V,U)))
def rema(x,R):
 for i in sorted(R,reverse=True):
  if x>>i&1:x^=R[i]
 return x
def proj(X,R):
 x=rema(sum(1<<j for j in X),R);Z=[]
 while x:
  a=x&-x;Z.append(a.bit_length()-1);x^=a
 return Z
out=[]
for B in range(4):
 L=loc(B); keep=[i for i in range(313)if i not in Q['cores'][B]['slots']]
 P0=[]
 for u in L:
  R={}
  for x in u:assert add(sum(1<<j for j in x),R)
  P0.append(R)
 for axis in range(3):
  a,b=[j for j in range(3)if j!=axis];R={}
  for x,y in product(L[a],[[j]for j in range(D[b])]):add(embed(x,y,D[b]),R)
  for x,y in product([[i]for i in range(D[a])],L[b]):add(embed(x,y,D[b]),R)
  d=len(R);assert d==len(L[a])*D[b]+len(L[b])*D[a]-len(L[a])*len(L[b])
  for i in keep:add(embed(supp(O['uvw'[a]][i]),supp(O['uvw'[b]][i]),D[b]),R)
  P1={}
  reduced=[]
  for i in keep:
   x=proj(supp(O['uvw'[a]][i]),P0[a]);y=proj(supp(O['uvw'[b]][i]),P0[b])
   reduced.append([i,x,y]);add(embed(x,y,D[b]),P1)
  assert len(P1)==len(R)-d
  print(B,axis,'wing dimension',d,'rank augmented',len(R),'regular gain',len(R)-d,flush=True)
  out.append(dict(block=B,free_axis=axis,wing_dimension=d,augmented_dimension=len(R),regular_gain=len(R)-d,
    reduced_anchor_pair_factors=reduced,projected_pair_dims=[D[a],D[b]]))
with open('FMM-A693-dyad-one-wing-independent-bit.json','x')as f:json.dump(out,f,separators=(',',':'));f.write('\n')
