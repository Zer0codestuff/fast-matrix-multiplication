#!/usr/bin/env python3
"""Exact pair availability, conservatively relaxing factor/class distinctions."""
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota4_ten_d6_s12'
J=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.map.json'));L=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.live.json'))
Codes=[list(map(int,l.split()))[6:16] for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s12_distance_m0.txt')]
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')][:7]
S=defaultdict(set);G={};raw=Counter()
for line in open(N+'_pair_options_corrected_m0.txt'):
 tag,*v=line.split();v=list(map(int,v))
 if tag=='profile':
  g,n=v[-2:];assert g not in G and F[g][:7]==v[:7];G[g]=n
  H=[]
  for e,f in enumerate(v[:7]):
   for t in bits(f):H.append(xor(t<<(4*j) for j in bits(D[e][2])))
  B=[];span={0}
  for x in H:
   if x not in span:B.append(x);span|={v^x for v in span}
  assert len(B)==6
  words=[0]
  for x in B:words+=[v^x for v in words]
  coeff={v:i for i,v in enumerate(words)}
  P={sum(((p&coeff[x]).bit_count()%2)<<j for j,x in enumerate(H)):p for p in range(64)}
  assert len(P)==64
 else:
  assert tag=='pair' and len(v)==13 and v[5]==0 and v[4] in P and v[4]!=0
  raw[g]+=1;S[g].add((P[v[4]],tuple(v[6:])))
assert raw==Counter({g:n for g,n in G.items() if n})
LL=((0,1,5),(0,2,3),(0,4,6))
def compatible(prov,modes,U):
 for g,Q in prov:
  if not (U[0]>>g&1):continue
  if all(any(U[LL[m][1]]>>h&1 and U[LL[m][2]]>>k&1 for h,k in H) for m,(v,H) in zip(modes,Q)):return True
 return False
A=defaultdict(list)
for i,c,u in L:
 assert J[i][0] in G
 A[i].append(c)
O={};overall=Counter()
for i,codes in A.items():
 q,w,modes,Z,T,H,prov=J[i]
 Q=sorted((p,m) for p,m in S[q] if Z>>p&1 and compatible(prov,modes,m))
 C=Counter(10-len(set(Codes[c])) for c in codes)
 one=sorted({p for p,m in Q})
 by=defaultdict(list)
 for p,m in Q:by[p].append(m)
 two=[]
 if C[2]:
  for p,t in combinations(one,2):
   def exists():
    for a in by[p]:
     for b in by[t]:
      U=tuple(v&u for v,u in zip(a,b))
      if all(U) and compatible(prov,modes,U):return True
    return False
   if exists():two.append((p,t))
 for u,k in C.items():overall[u, bool(u==0 or (one if u==1 else two))]+=k
 O[i]=(q,codes,one,two)
 print(i,'geom',q,'option signatures',len(Q),'one',len(one),'two',len(two),'code occupancy',dict(C),flush=True)
Path(N+'_pair_shared_gauges_corrected_m0.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
print('pairs and shared heavy gauge screens',dict(overall),'raw pairs',sum(raw.values()),'unique pair/mask signatures',sum(map(len,S.values())),flush=True)
