#!/usr/bin/env python3
"""Incomplete-until-proved ledger for the entire q3,k9 full-rank binary branch."""
import json,re
from collections import Counter
from pathlib import Path
H={i:(tuple(f),w,d,s) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
I={f:i for i,(f,w,d,s) in H.items()}
S={i:j for i,j,w in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
assert set(S)==set(H);assert all(S[S[i]]==i and H[i][1]==H[S[i]][1] for i in S)
R=Path('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_m0.txt')
refined=Path('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.log')
if refined.exists() and 'weighted code-geometry pairs' in refined.read_text():
 R=Path('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')

A={(i,c):w for i,w,c,m,y in (list(map(int,l.split())) for l in R.open()) if y}
assert all(48<=c<=53 and w==H[i][1] for (i,c),w in A.items())
C,L,CP,LP=set(),set(),set(),set()
def progress(p,condition):
 for l in p.read_text().splitlines():
  t=l.split()
  if not t or t[0]!='result' or len(t)<13:continue
  if not re.search(r'\bcomplete 1\b',l):continue
  f=tuple(map(int,t[1:8]));i=I[f];assert H[i][1]==int(t[8])
  D=C if condition=='center' else L
  P=CP if condition=='center' else LP
  for x in (0,1):
   if re.search(r'\b'+condition+r' '+str(x)+r'\b',l):
    (D if not x else P).add(i)
for p in Path('strassen_nested_quota3_nine_d6_center_wave').glob('batch*.result.txt'):progress(p,'center')
for p in Path('strassen_nested_quota3_nine_d6_combined_wave').glob('batch*.center.txt'):progress(p,'center')
for p in Path('strassen_nested_quota3_nine_d6_combined_wave').glob('batch*.line.txt'):progress(p,'line')
for p in Path('strassen_nested_quota3_nine_d6_combined_wave').glob('batch*.linepilot.txt'):progress(p,'line')
for p in Path('strassen_nested_quota3_nine_d6_refined_wave').glob('batch*.center.txt'):progress(p,'center')
for p in Path('strassen_nested_quota3_nine_d6_refined_wave').glob('batch*.line.txt'):progress(p,'line')

K=set()
Z=[Path('strassen_nested_quota3_nine_d6_center_chain_exact_m0.json'),*Path('.').glob('strassen_nested_quota3_nine_d6_center_*_chain_m0.json')]
for p in Z:
 if not p.exists():continue
 for q in json.load(open(p)):
  if not q['sat']:K.add((q['geom'],q['code']))
Z=list(Path('.').glob('strassen_nested_quota3_nine_d6_center*_square_parser_audit_m0.txt'))
Z+=list(Path('.').glob('strassen_nested_quota3_nine_d6_center_auto_*_square_m0.txt'))
for p in Z:
 for l in p.read_text().splitlines():
  t=l.split()
  if not t or t[0]!='profile':continue
  i=I[tuple(map(int,t[1:8]))]
  assert int(t[8])==H[i][1]
  incomplete,positive=int(t[12]),int(t[-1])
  if not incomplete and not positive:K.add((i,53))

for p in Path('.').glob('strassen_nested_quota3_nine_d6_four_double_*_four_double_m0.json'):
 for q in json.load(open(p)):
  if q['witness'] is None:K.add((q['geom'],q['code']))

stats=Counter();n=Counter();rem=[]
for (i,c),w in sorted(A.items()):
 j=S[i]
 if (i,c) in K or (j,c) in K:k='exact center continuation'
 elif i!=j and (j,c) not in A:k='mate low-words obstruction'
 elif c in (48,49) and (i in L or j in L):k='no doubled line'
 elif c!=49 and (i in C or j in C):k='no singleton center'
 else:k='not closed';rem.append((i,c,w))
 stats[k]+=w;n[k]+=1
print('initial exact-geometry + ≤4 necessary survivors',len(A),sum(A.values()))
print('complete direct center-negative',len(C),'center-positive',len(CP),'line-negative',len(L),'line-positive',len(LP))
print('orbit-code counts',dict(n))
print('weighted type counts',dict(stats))
print('remaining geometry orbits',len({i for i,c,w in rem}))
Path('strassen_nested_quota3_nine_d6_global_progress.json').write_text(json.dumps({'counts':n,'weighted':stats,'remaining':rem,
 'center_checked_negative':sorted(C),'line_checked_negative':sorted(L),'direct_exact':sorted(K)},separators=(',',':'))+'\n')
