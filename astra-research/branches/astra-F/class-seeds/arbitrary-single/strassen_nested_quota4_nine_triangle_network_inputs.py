#!/usr/bin/env python3
import json
from itertools import permutations,product
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits']
L={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_preF148.json'))['cells']}
P='strassen_nested_quota4_nine_joint_triangle_shared_embeddings_full_m0.in'
J=[]
with open(P) as f:
 n=int(next(f));H=[list(map(int,next(f).split())) for _ in range(n)]
 for l in f:
  r=list(map(int,l.split()))
  if (r[0],r[4]) in L:J.append(r)
U={tuple(r[:5]):r for r in J};assert len(U)==len(J)
A={tuple(r[:4]):r[4:] for l in open('strassen_nested_quota4_nine_general_star_tiles_m0.txt') if (r:=list(map(int,l.split())))}
checked={tuple(r[:5]) for l in open('strassen_nested_quota4_nine_general_star_covariances_m0.txt') if (r:=list(map(int,l.split())))}
assert all(k in checked for k in U if k[4]<=16)
print(n)
for r in H:
 c=r[0];T=D[c]['weight3'];p=[[] for i in range(9)]
 def deg(j):return sum(u>>j&1 for u in T)
 S={k:[i for i in range(9) if deg(i)==k] for k in range(5)};S={k:v for k,v in S.items() if v}
 perm=set()
 for q in product(*(permutations(v) for v in S.values())):
  M={u:v for s,t in zip(S.values(),q) for u,v in zip(s,t)}
  V=[sum(1<<M[j] for j in range(9) if u>>j&1) for u in T]
  if set(V)==set(T):perm.add(tuple(T.index(u) for u in V))
 print(*r,len(perm),*(i for q in sorted(perm) for i in q))
for k,r in U.items():
 q=A.get(k[:4],[]) if k[4]<=16 else []
 print(*r, int(k[4]<=16),len(q),*q)
