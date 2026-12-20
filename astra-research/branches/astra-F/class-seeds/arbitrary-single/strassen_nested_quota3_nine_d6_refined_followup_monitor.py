#!/usr/bin/env python3
"""Finite local response to exact center-positive geometry cells produced by the refined sweep."""
import json,re,time,subprocess
from pathlib import Path
D=Path('.')
H={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
P={i:j for i,j,w in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
G=set()
for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt'):
 i,w,c,m,y=map(int,l.split())
 if y and c in (50,51,53):G.update((i,P[i]))
handled={36341,36388,7012,7096,9079,9093,9123}
for f in D.glob('strassen_nested_quota3_nine_d6_center_auto_*_m0.in'):
 if not re.fullmatch(r'strassen_nested_quota3_nine_d6_center_auto_\d+_m0\.in',f.name):continue
 stem=f.name[:-6]
 # Skip past inputs only if there is at least a completed local chain or square result.
 if not (D/(stem+'_chain_m0.json')).exists():continue
 for l in f.read_text().splitlines():handled.add(H[tuple(map(int,l.split()[:7]))][0])
handled|={P[i] for i in handled}
for step in range(24):
 Q={}
 for f in (D/'strassen_nested_quota3_nine_d6_refined_wave').glob('batch*.center.txt'):
  for l in f.read_text().splitlines():
   if 'complete 1 center 1' not in l:continue
   t=l.split();key=tuple(map(int,t[1:8]));i,w=H[key]
   if i in handled or i not in G:continue
   Q[i]=' '.join(map(str,(*key,w)))
 if Q:
  I=[]
  for i in sorted(Q):
   if P[i] in I:continue
   I.append(i)
  for start in range(0,len(I),6):
   ids=I[start:start+6];stem=f'strassen_nested_quota3_nine_d6_center_auto_{ids[0]}'
   (D/(stem+'_m0.in')).write_text(''.join(Q[i]+'\n' for i in ids))
   print('template followup',ids,flush=True)
   with open(stem+'_m0.log','w') as f:
    q=subprocess.run(['zsh','strassen_nested_quota3_nine_d6_center_followup.sh',stem],stdout=f,stderr=subprocess.STDOUT)
   if q.returncode:raise SystemExit(f'failed {ids}')
   sq=D/(stem+'_square_m0.txt')
   if sq.exists() and any(l.startswith('witness ') for l in sq.read_text().splitlines()):
    subprocess.run(['python3','-B','strassen_nested_quota3_nine_d6_square_witness_verify.py',str(sq)],check=True)
   handled.update(ids);handled.update(P[i] for i in ids)
   print('template followup done',ids,flush=True)
 time.sleep(45)
print('bounded followup window done')
