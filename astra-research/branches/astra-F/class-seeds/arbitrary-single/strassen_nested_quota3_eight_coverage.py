#!/usr/bin/env python3
"""Track exact exclusions without counting timeout/cutoff/partial runs."""
from pathlib import Path
from collections import Counter,defaultdict
import argparse,json
P=Path('.')
def main(a):
 D=json.loads((P/'strassen_nested_quota3_eight_coloop_summary.json').read_text())
 I={tuple(f):i for i,(f,w,c,s) in enumerate(D['reps'])}
 R={i:{'footprint':f,'weight':w,'R2_span':s,'coloops':c,'closed_d1':[],'closed_d2':[]} for i,(f,w,c,s) in enumerate(D['reps'])}
 for i,r in R.items():
  if r['coloops']:
   for j in (1,2):r[f'closed_d{j}'].append('F89 complete rectangle contained')
  if r['R2_span']<2:r['closed_d2'].append('F86 rank-two incidence span <2')
 for j,name in [(1,'single_double_fano'),(2,'square_join')]:
  for s in a.graphs:
   p=P/f'strassen_nested_quota3_eight_{name}{s}_safe_m0.txt'
   if not p.is_file():continue
   for l in p.open():
    u,*x=l.split();x=list(map(int,x));assert u=='profile' and len(x)==17
    i=I[tuple(x[:7])]
    assert x[7]==R[i]['weight'] and x[8]==R[i]['R2_span']
    if not x[11] and not x[-1]:R[i][f'closed_d{j}'].append('exact anchored graph '+str(s))
 for p in P.glob('strassen_nested_quota3_eight_allgauge_fano_sat_geom*_d*.json'):
  u=json.loads(p.read_text())
  i=u['geom'];j=u['doubles']
  assert R[i]['footprint']==u['foot']
  if u['sat'] is False:R[i][f'closed_d{j}'].append(('DRAT verified ' if u.get('drat_verified',False) else 'native XOR solver UNSAT ')+p.name)
  elif u['sat'] is True:print('exact positive witness:',p.name)
 # Each completed shard row is itself an exact proof; a pending computation contributes nothing else.
 for p in (P/'strassen_nested_quota3_eight_square_joinlast_prefix_m0.txt',
           P/'strassen_nested_quota3_eight_square_joinlast_shard0_m0.txt',
           P/'strassen_nested_quota3_eight_square_joinlast_shard1_m0.txt'):
  if not p.is_file():continue
  for l in p.open():
   row=l.split()
   if len(row)!=18:continue
   assert row[0]=='profile'
   x=list(map(int,row[1:]));i=I[tuple(x[:7])]
   assert x[7]==R[i]['weight'] and x[8]==R[i]['R2_span']
   if not x[11] and not x[-1]:R[i]['closed_d2'].append('exact anchored square '+p.name)
 swap=P/'strassen_nested_quota3_geometry_pair_swap_m0.json'
 if swap.is_file():
  perm=json.loads(swap.read_text())['perm']
  assert len(perm)==len(R) and all(perm[perm[i]]==i and R[i]['weight']==R[perm[i]]['weight'] for i in R)
  for i,t in R.items():
   j=perm[i]
   if i==j:continue
   for m in (1,2):
    k=f'closed_d{m}'
    if not t[k] and R[j][k]:t[k].append(f'exact paired-mode transpose of footprint {j}')
 counts=Counter();N=Counter()
 for i,r in R.items():
  k=tuple(bool(r[f'closed_d{j}']) for j in (1,2));counts[k]+=r['weight'];N[k]+=1
 print('both/one/none closure weights:',counts,'orbits:',N)
 meta={k[0]+2*k[1]:{'footprints':v,'orbits':N[k]} for k,v in counts.items()}
 (P/'strassen_nested_quota3_eight_coverage_latest.json').write_text(json.dumps({'total':sum(counts.values()),'coverage':meta,'orbits':R},separators=(',',':'))+'\n')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--graphs',nargs='*',default=['110','225','3000','8000','last']);main(p.parse_args())
