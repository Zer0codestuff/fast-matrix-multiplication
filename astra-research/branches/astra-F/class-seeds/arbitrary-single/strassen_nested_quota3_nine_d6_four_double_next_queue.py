#!/usr/bin/env python3
import json,sys
from pathlib import Path
D=Path('.')
tag=sys.argv[1]
L=json.load(open('strassen_nested_quota3_nine_d6_global_progress.json'))
R={(i,c) for i,c,w in L['remaining'] if c in (48,52)}
H={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
P={i:j for i,j,w in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
Q={}
for f in (D/'strassen_nested_quota3_nine_d6_refined_wave').glob('batch*.center.txt'):
 for l in f.read_text().splitlines():
  if 'complete 1 center 1' not in l:continue
  t=l.split();key=tuple(map(int,t[1:8]));i,w=H[key]
  if any((i,c) in R or (P[i],c) in R for c in (48,52)):Q[i]=' '.join(map(str,(*key,w)))
I=[]
for i in sorted(Q):
 if P[i] not in I:I.append(i)
files=[]
for k in range(0,len(I),8):
 ids=I[k:k+8];stem=f'strassen_nested_quota3_nine_d6_four_double_F{tag}_{ids[0]}_m0.in';print(k//8,ids)
 (D/stem).write_text(''.join(Q[i]+'\n' for i in ids));files.append(stem)
(D/f'strassen_nested_quota3_nine_d6_four_double_wave_F{tag}_m0.in').write_text(''.join(f+'\n' for f in files))
print('complete-positive representatives newly queued',len(I),'physical geometry orbit count',sum(1 if i==P[i] else 2 for i in I))
