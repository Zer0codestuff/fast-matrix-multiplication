#!/usr/bin/env python3
"""Conservative local ledger for the cap-only frontier; optional DRAT-only accounting."""
from collections import Counter,defaultdict
import json,sys
from pathlib import Path
D=json.load(open('strassen_nested_quota4_nine_cap_anchor_orbits_m0.json'));reps={tuple(r) for r in D['reps']};covers=D['coverage'];A={i for i,j,r,s,*t in covers};G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];drat='--proof' in sys.argv[1:]
P=Path('.');K=defaultdict(list);whole=set()
for p in P.glob('strassen_nested_quota4_nine_code_sat_g*_c13_capinjective*.json'):
 q=json.load(p.open());
 if q['sat'] is not False or (drat and not q.get('drat_verified')):continue
 if '_anchor' not in p.name:whole.add(q['geom']);continue
 a=p.name.split('_anchor',1)[1].split('_',1)[0]
 if a=='all':whole.add(q['geom']);continue
 K[q['geom'],int(a)].append(p.name)
for v in ('plane','two_planes'):
 for p in P.glob(f'strassen_nested_quota4_nine_cap_{v}_g*_a*_hitting*.json'):
  q=json.load(p.open());
  if q['sat'] is not False or (drat and not q.get('verified_proof')):continue
  K[q['case'],q['anchor']].append(p.name)
F131=Path('strassen_nested_quota4_nine_cap_pinned_outer_projection_cells_m0.json')
if F131.exists():
 for q in json.load(F131.open()):
  if not q['charts_left']:K[q['case'],q['anchor']].append('F131 exact projection replay')

for i,j,r,s,*t in covers:
 if i in whole or r in whole:K[r,s].append(f'geometry {i if i in whole else r}')
closed=Counter(i for i,j,r,s,*t in covers if (r,s) in K)
all0=Counter(i for i,j,r,s,*t in covers)
complete=[i for i in sorted(A) if closed[i]==all0[i]]
print('proof-only (DRAT + exact analytic)',drat,'representatives closed',len(reps&K.keys()),'of',len(reps),'physical duplicate anchor records',sum(closed.values()),'of',sum(all0.values()))
print('per geometry',[(i,closed[i],all0[i]) for i in sorted(A)])
print('closed geometries',complete,'weighted',sum(G[i][1] for i in complete))
Path('strassen_nested_quota4_nine_cap_checkpoint'+('_proof' if drat else '')+'_m0.json').write_text(json.dumps({'proof_only':drat,'closed_geometries':complete,'weighted':sum(G[i][1] for i in complete),'closed_anchor_reps':[(*x,K[x]) for x in sorted(reps&K.keys())],'anchor_reps_remaining':sorted(reps-K.keys())},separators=(',',':'))+'\n')
