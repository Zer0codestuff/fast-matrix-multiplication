#!/usr/bin/env python3
from pathlib import Path
from collections import defaultdict
N='strassen_nested_quota5_ten_d5_s11'
look={tuple(v[:1]+v[3:6]):v[6:] for v in (list(map(int,l.split())) for l in open(N+'_weighted_pencil_tiles_joint_m0.txt'))}
assert len(look)==1296 and all(len(L)==68 for L in look.values())
k=Path(N+'_joint_rank4_embeddings_m0.in').read_text().splitlines();n=int(k[0]);prev={(i,c) for i,w,g,h,c,u in (map(int,l.split()) for l in open(N+'_pencil_embeddings_joint_m0.txt')) if u}
assert len(prev)==28
print(*k[:n+1],sep='\n')
R=set()
for q,g,h,j,c,p,d,*v in (map(int,l.split()) for l in k[n+1:]):
 if (q,c) not in prev:continue
 M0=tuple(v[:6]);K0=tuple(v[6:]);assert len(K0)==d
 P=tuple(look[q,g,h,j])
 R.add((q,0,0,0,c,p,len(K0),*M0,*P,*K0))
for r in sorted(R):print(*r)
