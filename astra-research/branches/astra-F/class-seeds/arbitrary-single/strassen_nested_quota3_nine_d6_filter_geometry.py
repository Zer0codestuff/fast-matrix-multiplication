#!/usr/bin/env python3
"""Geometric cuts for minimum q<=3,k=9 full exterior coefficient rank."""
import json
from pathlib import Path
from collections import Counter
from strassen_nested_quota3_nine_code_utility import bits, xor, rank
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
C=[t[2] for t in D[:7]]
G=Path('strassen_nested_quota3_nine_d6_reduced_geometry_m0.json')
J=json.loads(G.read_text())
K=[];n=Counter();r=Counter()
for i,(f,w,d,s) in enumerate(J['orbits']):
 cols=[xor(p<<(4*j) for j in bits(c)) for c,l in zip(C,f) for p in bits(l)]
 assert len(cols)==10 and rank(cols)==6
 h='survive'
 if d>=8:h='F89 rectangle'
 elif any(rank(cols[:k]+cols[k+1:])==5 for k in range(10)):h='F106 unit pattern'
 n[h]+=w;r[h]+=1
 if h=='survive':K.append((i,f,w,d,s))
assert sum(n.values())==J['unique']
print('raw',J['unique'],'orbits',len(J['orbits']))
print('cuts by ordered reason',dict(n))
print('orbit representatives by ordered reason',dict(r))
Path('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json').write_text(json.dumps({'counts':n,'orbit_counts':r,'orbits':K},separators=(',',':'))+'\n')
Path('strassen_nested_quota3_nine_d6_filtered_geometry_m0.in').write_text(''.join(' '.join(map(str,(*f,w)))+'\n' for i,f,w,d,s in K))
