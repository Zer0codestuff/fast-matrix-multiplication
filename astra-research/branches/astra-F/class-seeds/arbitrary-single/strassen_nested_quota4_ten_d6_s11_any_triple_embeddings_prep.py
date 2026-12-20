#!/usr/bin/env python3
"""Cross static physical ranks with each attainable shared gauge sector for an arbitrary outer triple."""
from collections import defaultdict, Counter
from pathlib import Path
import sys
N='strassen_nested_quota4_ten_d6_s11'
T=sys.argv[1]
I=[list(map(int,l.split())) for l in open(N+'_shortening_m0.in')]
n=I[0][0];k=I[n+1][0];C={i:s for i,w,B,A,Z,z,*s in I[n+k+2:]}
W={i:(w,Z,A,B) for i,w,B,A,Z,z,*s in I[n+k+2:]}
S=defaultdict(list)
for i,c,u in (map(int,l.split()) for l in open(N+'_shortening_m0.txt')):
 if u:S[i].append(c)
G=defaultdict(set)
for i,w,m,g,h,j,*L in (map(int,l.split()) for l in open(N+'_any_triple_'+T+'_m0.txt')):
 w0,*M=W[i]
 assert w==w0 and len(L)==6 and all(not(a&~b) for a,b in zip(L,L[1:]))
 G[i].add(tuple([a&b for a,b in zip(L,M)]+L[3:]))
H=set(int(l.split()[0]) for l in open(N+'_any_triple_'+T+'_m0.in'))
assert set(G)==H
Good={}
for i,V in sorted(G.items()):
 U=[]
 for m in sorted(V,key=lambda t:(-sum(b.bit_count() for b in t),t)):
  if any(all(not(a&~b) for a,b in zip(m,M)) for M in U):continue
  U.append(m)
 assert U
 Good[i]=U
print('geometries',len(Good),'unique profiles',sum(map(len,G.values())),'Pareto',sum(map(len,Good.values())),'eligible before',sum(len(S[i]) for i in Good),'torus chart cells',sum(len(U)*len(S[i]) for i,U in Good.items()),file=sys.stderr)
with open(N+'_any_triple_'+T+'_embeddings_m0.in','w') as F:
 print(*I[0],file=F)
 for row in I[1:n+1]:print(*row,file=F)
 print(len(Good),file=F)
 for row in I[n+2:n+k+2]:
  if row[0] in Good:print(*row,file=F)
 for i,U in Good.items():
  for g,M in enumerate(U):print(i,g,*M,len(S[i]),*S[i],file=F)
