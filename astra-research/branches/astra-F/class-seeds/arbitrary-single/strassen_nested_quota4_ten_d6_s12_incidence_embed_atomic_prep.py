#!/usr/bin/env python3
from collections import defaultdict
import json
N='strassen_nested_quota4_ten_d6_s12'
J=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.map.json'))
H={i:A for q,i,W,A in (map(int,l.split()) for l in open(N+'_rank3_gauge_exact_m0.txt'))}
O=open(N+'_incidence_embed_gauge_exact_m0.in').read().splitlines(); nn=int(O[0])
L=defaultdict(set)
for i,w,c,m,u in (map(int,l.split()) for l in open(N+'_incidence_embed_gauge_exact_m0.txt')):
 if u:L[i].add(c)
A={}
for l in O[nn+1:]:
 i,w,A0,B,Z,n,*C=map(int,l.split())
 if i not in L:continue
 assert set(C[:n])>=L[i]
 one,pairs,*P=C[n:];T=list(zip(P[::2],P[1::2]));assert pairs==len(T)
 A[i]=(w,B,Z,one,T)
U=defaultdict(int);S=defaultdict(set);F={}
with open(N+'_incidence_embed_atomic_m0.in','w') as Out:
 for l in O[:nn+1]:print(l,file=Out)
 for row,l in enumerate(open(N+'_rank3_gauge_atomic_m0.txt')):
  q,i,z,a,n,*G=map(int,l.split())
  assert q==J[i][0] and n==len(G) and len(set(G))==n and not S[i]&set(G)
  S[i].update(G);U[i]|=a
  if i not in L:continue
  w,B,Z,one,T=A[i];Z&=z;one&=Z
  P=[(p,t) for p,t in T if one>>p&one>>t&1]
  C=sorted(L[i])
  print(row,w,a,B,Z,len(C),*C,one,len(P),*(p for q in P for p in q),file=Out)
  F[row]=(q,i,z,a,G)
assert H==dict(U) and sum(len(S[i]) for i in L)==427620 and sum(map(len,S.values()))==726330
json.dump(F,open(N+'_incidence_embed_atomic_m0.map.json','w'),separators=(',',':'))
print('exact common-heavy-tuple masks',len(F),'selected gauge tuples',sum(len(t[4]) for t in F.values()))
