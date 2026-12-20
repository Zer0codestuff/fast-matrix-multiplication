#!/usr/bin/env python3
"""Resumable exact all-gauge SAT queue. A timeout is not a negative."""
import argparse,json,subprocess,sys
from pathlib import Path
from math import prod
from collections import Counter
P=Path('.')
def main(a):
 D=json.loads((P/'strassen_nested_quota3_eight_coloop_summary.json').read_text())
 pair_stats={}
 if a.pair_catalogue:
  for l in Path(a.pair_catalogue).read_text().splitlines():
   if l.startswith('profile '):
    x=list(map(int,l.split()[1:]));pair_stats[tuple(x[:7])]=x[-1]
 skip=set()
 if a.skip_graph:
  j='single_double_fano' if a.doubles==1 else 'square_join'
  for l in Path(f'strassen_nested_quota3_eight_{j}110_safe_m0.txt').read_text().splitlines():
   x=list(map(int,l.split()[1:]))
   if not x[-1] and not x[11]:skip.add(tuple(x[:7]))
 if a.coverage:
  for t in json.loads(Path(a.coverage).read_text())['orbits'].values():
   if t[f'closed_d{a.doubles}']:skip.add(tuple(t['footprint']))
 if a.exclude_catalogue:
  for row in Path(a.exclude_catalogue).open():
   if row.startswith('profile '):skip.add(tuple(map(int,row.split()[1:8])))
 other=set()
 if a.other_closed:
  other={int(i) for i,t in json.loads(Path(a.other_closed).read_text())['orbits'].items() if t[f'closed_d{3-a.doubles}']}
 R=[]
 raw=[list(map(int,l.split()))[2::3] for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[8:]]
 for i,(f,w,colo,r) in enumerate(D['reps']):
  if colo or r<a.min_rank2 or r>a.max_rank2 or r<a.doubles or tuple(f) in skip:continue
  if a.pair_catalogue and tuple(f) not in pair_stats:continue
  if a.other_closed and i not in other:continue
  C=[sum(all((not (x>>t&1) or t in g) for t in range(1,16)) for g in raw) for x in f]
  R.append((pair_stats.get(tuple(f),0),prod(C),i,r,w))
 R.sort()
 count=Counter();q=0
 for pair_count,degree,i,r,w in R:
  base=P/f'strassen_nested_quota3_eight_allgauge_fano_sat_geom{i}_d{a.doubles}{"_pairs" if a.pair_catalogue else ""}{"_relaxed" if a.relaxed_cut else ""}{"_marked" if a.marked_pair else ""}{"_otherclosed" if a.other_closed else ""}'
  p=base.with_suffix('.json')
  if p.is_file():
   s=json.loads(p.read_text())['sat']
   if s is not None or not a.retry_unknown:
    count[s]+=w
    continue
  if q>=a.limit:break
  q+=1
  print('start',i,r,w,degree,'pairs',pair_count,flush=True)
  z=subprocess.run([sys.executable,'-B','strassen_nested_quota3_eight_allgauge_fano_sat.py','--case',str(i),'--rank2',str(r),'--doubles',str(a.doubles),'--seconds',str(a.seconds)]+(['--pair-catalogue',a.pair_catalogue] if a.pair_catalogue else [])+(['--marked-pair'] if a.marked_pair else [])+(['--relaxed-cut'] if a.relaxed_cut else [])+(['--other-closed',a.other_closed] if a.other_closed else []),capture_output=True,encoding='utf-8')
  base.with_suffix('.queue.log').write_text(z.stdout+z.stderr)
  if z.returncode:
   print('runner failure',i,z.returncode,flush=True)
   continue
  s=json.loads(p.read_text())['sat'];count[s]+=w
  print('done',i,s,'orbits tested this run',q,'weighted tally',count,flush=True)
  if s is True:break
 print('queue complete',q,count,flush=True)
P0=argparse.ArgumentParser()
P0.add_argument('--marked-pair',action='store_true');P0.add_argument('--relaxed-cut',action='store_true');P0.add_argument('--coverage');P0.add_argument('--other-closed');P0.add_argument('--exclude-catalogue');P0.add_argument('--pair-catalogue');P0.add_argument('--skip-graph',action='store_true');P0.add_argument('--doubles',type=int,choices=(1,2),default=1);P0.add_argument('--seconds',type=int,default=40);P0.add_argument('--limit',type=int,default=20)
P0.add_argument('--min-rank2',type=int,default=1);P0.add_argument('--max-rank2',type=int,default=5);P0.add_argument('--retry-unknown',action='store_true')
if __name__=='__main__':main(P0.parse_args())
