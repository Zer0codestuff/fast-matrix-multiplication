#!/usr/bin/env python3
from collections import defaultdict, Counter
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota5_ten_d5_s11'
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_ten_d5_geometry_m0.in')]
G=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')][:7]
J=json.load(open(N+'_joint_gauge_embeddings_m0.map.json'))
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
O=defaultdict(set)
for l in open(N+'_pair_options_m0.txt'):
 tag,*v=l.split();v=list(map(int,v))
 if tag=='profile':
  q,n=v[-2:];f=v[:7];assert f==F[q][:-1]
  L=[dy(G[e][2],t) for e in range(7) for t in bits(f[e])]
  Y=[0]
  for x in L:
   if x not in Y:Y+=[y^x for y in Y]
  assert len(Y)==32
  cp={v:i for i,v in enumerate(Y)}
  P={sum(((p&cp[x]).bit_count()%2)<<j for j,x in enumerate(L)):p for p in range(32)}
 else:
  assert tag=='pair' and v[5]==0
  a,b=tuple(v[:2]),tuple(v[2:4]);assert a<b
  O[q].add((P[v[4]],a,tuple(v[6:])))
LL=((0,1,5),(0,2,3),(0,4,6))
E=[]
for i,d in enumerate(J):
 q,w,md,Z,A,B,C=d;assert md==[2]
 for g,V in C:
  for z,HK in V:
   for h,k in HK:
    N0=((0,g),(4,h),(6,k))
    R={(p,*a,B) for p,a,M in O[q] if Z>>p&1 and all(M[e]>>v&1 for e,v in N0)}
    E.append((q,(g+1)|((h+1)<<6)|((k+1)<<12),R))
with open(N+'_one_anchor_quartets_m0.in','w') as Out:
 for q,g,R in sorted(E):
  if not R:continue
  print(q,g,1,2,*F[q][:-1],len(R),file=Out)
  for a in sorted(R):print(*a,file=Out)
print('gauge tuples',len(E),'nonempty',[sum(bool(R) for q,g,R in E if q==j) for j in range(6)],'anchors',sum(len(R) for q,g,R in E))
