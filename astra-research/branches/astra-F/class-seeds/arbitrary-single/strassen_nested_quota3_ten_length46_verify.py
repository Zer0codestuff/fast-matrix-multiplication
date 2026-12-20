#!/usr/bin/env python3
"""Independent raw-code coverage, and direct basis replay of the six nonthin rows."""
from pathlib import Path
import json
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
D='strassen_nested_quota3_corrected_geometry_d6_s13_distance_m0'
Geo=[list(map(int,l.split())) for l in open(D+'.txt')]
Raw=[list(map(int,l.split())) for l in open(D+'_rank2.txt')]
X=[t for t in json.load(open('strassen_nested_quota3_ten_d6_distance_augmented_m0.json')) if t[0]==13]
assert len(X)==len(Geo)==len(Raw)==14 and sum(g[-1] for g in Geo)==1458
assert sum(len(t[5]) for t in X)==180
F=[int(l.split()[2]) for l in Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[:7]]
Seq={}
for (s,i,f,w,b,Z,h),g,r in zip(X,Geo,Raw):
 assert g==r[:8]==f+[w]
 P={xor(b[j] for j in bits(u)) for u in range(64)};assert len(P)==64 and min(a.bit_count() for a in P if a)>=4
 X1={min(q^u for u in P) for q in range(8192) if q not in P and all((q^u).bit_count()>=4 for u in P)}
 assert X1==set(Z)
 B0=[];V=[xor(p<<(4*j) for j in bits(c)) for c,u in zip(F,f) for p in bits(u)]
 for v in V:
  if rank(B0+[v])>len(B0):B0.append(v)
 numeric={xor(B0[j] for j in bits(v)):v for v in range(64)}
 E0=[sum((numeric[v]>>j&1)<<i for i,v in enumerate(V)) for j in range(6)]
 assert {xor(u for j,u in enumerate(E0) if z>>j&1) for z in range(64)}==P
 for j,q in enumerate(Z):
  Q=[xor((E0+[q])[j] for j in bits(u)) for u in range(128)]
  codes={v for v in range(1,128) if Q[v] in r[8:]}
  if rank(codes)>=3:Seq[i,j,w]=codes

assert len(Seq)==6
D2='strassen_nested_quota3_ten_d6_s13_embeddings_m0'
I=[list(map(int,l.split())) for l in open(D2+'.in')];assert I[0]==[28]
C=json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits'];assert len(C)==28
nodes=0;tests=0;total=0
for i,j,w,k,*L in I[29:]:
 S=[set(bits(a|(b<<64))) for a,b in zip(L[::2],L[1::2])]
 assert S[0]==Seq[i,j,w] and k==rank(S[0])
 for c in C:
  K=c['formal_image_basis'];Q=[xor(K[j] for j in bits(v)) for v in range(128)]
  N={u:j for j in range(3) for u in c[f'weight{j+2}']}
  if k<10-len(c['occupancy']) or any(len(c[f'weight{j+2}'])>len(S[j]) for j in range(3)):continue
  # Different basis selection rule: prioritize short relations, then support order.
  def choose(vs):
   span={0};A=[]
   while len(A)<7:
    V=min((v for v in vs if v not in span),key=lambda u:(-sum((u^z) in N for z in span),u.bit_count(),u))
    A.append(V);span|={u^V for u in list(span)}
   return A
  K=choose(Q);M=[xor(K[j] for j in bits(v)) for v in range(128)]
  A=[]
  for j in range(7):
   A.append([(v^(1<<j),N[M[v]]) for v in range(1<<j,1<<(j+1)) if M[v] in N])
  def rec(D,t):
   global nodes
   nodes+=1
   if t==7:return True
   cand=set(range(1,128))-set(D)
   for v,k in A[t]:cand&={z^D[v] for z in S[k]}
   return any(rec(D+[z^u for u in D],t+1) for z in sorted(cand))
  tests+=1
  assert not rec([0],0),(i,j,c)
 total+=1
assert total==6 and tests==34
O=[list(map(int,l.split())) for l in open(D2+'.txt')];assert len(O)==6 and all(o[3]==0 for o in O)
print('14 geometry orbits, 180 exact distance4 extensions, 174 thin, 6 remaining, 34 independent negative embeddings, nodes',nodes)
