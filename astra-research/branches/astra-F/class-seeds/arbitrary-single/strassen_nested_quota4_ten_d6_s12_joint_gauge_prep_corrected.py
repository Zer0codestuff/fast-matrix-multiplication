#!/usr/bin/env python3
"""Intersect the exact line constraints on a shared central leaf gauge."""
from pathlib import Path
from collections import defaultdict,Counter
import json,itertools
N='strassen_nested_quota4_ten_d6_s12';P=Path('.')
O=Path(N+'_embeddings_m0.in').read_text().splitlines();nn=int(O[0])
T={i:(w,r3,r4,r2) for i,w,r3,r4,r2 in (map(int,l.split()) for l in O[nn+1:])}
C=defaultdict(list)
for i,w,c,m,u in (map(int,l.split()) for l in open(N+'_embeddings_corrected_m0.txt')):
 if u:C[i].append(c)
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s12_distance_m0.txt')]
D=[list(map(int,l.split())) for l in Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[8:]]
G=[set(v[2::3]) for v in D]
LL=((0,1,5),(0,2,3),(0,4,6))
E=defaultdict(lambda:defaultdict(lambda:defaultdict(dict)))
Q=Counter()
for i,w,mode,g,h,k,l3,l4,l5 in (map(int,l.split()) for l in open(N+'_line_gauge_tiles_kernel_m0.txt')):
 if i not in C:continue
 assert w==T[i][0] and all(set(j for j in range(1,16) if F[i][e]>>j&1)<=G[g0] for e,g0 in zip(LL[mode],(g,h,k)))
 E[i][mode][g].setdefault((l3,l4,l5),[]).append((h,k));Q[i,mode]+=1
assert set(E)==set(C)
R=[]
S={}
for i,w,mode,*f in (map(int,l.split()) for l in open(N+'_line_gauge_tiles_m0.in')):
 if i not in C:continue
 assert F[i]==f+[w]
 expected=1
 for e in LL[mode]:expected*=sum(set(j for j in range(1,16) if f[e]>>j&1)<=g for g in G)
 assert Q[i,mode]==expected
 assert mode not in S.setdefault(i,set());S[i].add(mode)
assert set(S)==set(C) and all(S[i]==set(E[i]) for i in S)
with open(N+'_joint_gauge_embeddings_corrected_m0.in','w') as F0:
 for l in O[:nn+1]:print(l,file=F0)
 for i,H in E.items():
  w,r3,r4,r2=T[i];J=defaultdict(list)
  modes=sorted(H)
  for g in sorted(set.intersection(*(set(H[m]) for m in modes))):
   for j in itertools.product(*(H[m][g].items() for m in modes)):
    A,B,Z=r3,r4,r2
    for (r2p,r3p,r4p),h in j:Z&=r2p;A&=r3p;B&=r4p
    J[Z,A,B].append((g,j))
  for (Z,A,B),g in J.items():
    rid=len(R);print(rid,w,A,B,Z,len(C[i]),*C[i],file=F0)
    R.append((i,w,modes,Z,A,B,g))
Path(N+'_joint_gauge_embeddings_corrected_m0.map.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
print('distinct joint masks',len(R),'complete gauge-line rows',sum(Q.values()),'geometry supports',Counter(len(v) for v in S.values()))
