#!/usr/bin/env python3
"""Intersect exact (4,4,4) two-word pencil masks and compatible light retained-triple gauge masks."""
from collections import defaultdict, Counter
from pathlib import Path
from itertools import product
import sys
N='strassen_nested_quota5_ten_d5_s11'
look={tuple(v[:1]+v[3:6]):v[6:] for v in (list(map(int,l.split())) for l in open(N+'_pencil_tiles_checked_m0.txt'))}
assert len(look)==1296
k=Path(N+'_joint_rank4_embeddings_m0.in').read_text().splitlines();n=int(k[0]);prev={(i,c) for i,w,g,h,c,u in (map(int,l.split()) for l in open(N+'_joint_rank4_embeddings_m0.txt')) if u}
print(*k[:n+1],sep='\n')
print('rank4 predecessor',len(prev),file=sys.stderr)
V={}
for f in sorted(Path('.').glob(N+'_arbitrary_tile_*_m0.txt')):
 if 'gauge tuples' not in f.with_suffix('.log').read_text():continue
 tri=tuple(map(int,f.name.split('_')[-2]));Z=defaultdict(set)
 for x,w,m,a,b,c,*L in (map(int,l.split()) for l in f.open()):
  q=(a,b,c);H=tuple(z for j,z in zip(tri,q) if j in (0,4,6));Z[x,H].add(tuple(L))
 V[tri]=Z
print('additional tiles parsed',sorted(V),file=sys.stderr)
G=defaultdict(set)
for q,g,h,j,c,p,d,*v in (map(int,l.split()) for l in k[n+1:]):
 if (q,c) not in prev:continue
 M0=tuple(v[:6]);K0=tuple(v[6:]);assert len(K0)==d
 P=tuple(look[q,g,h,j])
 best=(sum(u.bit_count() for u in M0),(M0,))
 for t,Z in V.items():
  H=tuple({0:g,4:h,6:j}[e] for e in t if e in (0,4,6))
  if (q,H) in Z:
   M=tuple(sorted(set(tuple(x&y for x,y in zip(M0,a)) for a in Z[q,H])))
   key=(max(sum(v.bit_count() for v in m) for m in M),M)
   best=min(best,key)
 G[q,c,p,K0,P].update(best[1])
C=0
for (q,c,p,K,P),S in sorted(G.items()):
 for M in sorted(S):
  print(q,0,0,0,c,p,len(K),*M,*P,*K);C+=1
print('profile rows',C,file=sys.stderr)
