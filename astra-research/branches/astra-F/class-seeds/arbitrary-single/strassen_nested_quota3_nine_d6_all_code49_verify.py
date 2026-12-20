#!/usr/bin/env python3
"""Independent coverage proof for the complete surviving q3,k9 doubled-Fano-line sector."""
from pathlib import Path
import json,re
D={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
I={i:w for i,w in D.values()}
P={i:j for i,j,w in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
assert P.keys()==I.keys() and all(P[P[i]]==i and I[i]==I[P[i]] for i in I)
C={i:w for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')) if c==49 and u}
Y=set();Z=set()
for stem in ['strassen_nested_quota3_nine_d6_combined_wave','strassen_nested_quota3_nine_d6_refined_wave']:
 for ext in ('.line.txt','.linepilot.txt'):
  for p in Path(stem).glob('batch*'+ext):
   for s in p.open():
    v=s.split()
    if len(v)<9 or v[0]!='result' or not re.search(r'\bcomplete 1\b',s):continue
    i,w=D[tuple(map(int,v[1:8]))];assert w==int(v[8])
    if re.search(r'\bline 0\b',s):Y.add(i)
    else:
     assert re.search(r'\bline 1\b',s);Z.add(i)
assert len(C)==5430 and sum(C.values())==1114803 and not Z
assert all(w==I[i] for i,w in C.items())
assert set(C)<=Y|{P[i] for i in Y}
assert set(C)=={P[i] for i in C}
print('complete doubled-Fano-line geometries',len(C),'weighted',sum(C.values()),'direct',len(C.keys()&Y),'paired mode transport',len(C.keys()-Y),'positive',len(Z))
