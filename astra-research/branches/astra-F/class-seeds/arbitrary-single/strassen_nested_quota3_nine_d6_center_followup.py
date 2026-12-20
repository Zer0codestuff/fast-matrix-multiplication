#!/usr/bin/env python3
"""Prepare exact square joins on selected complete positive center template ledgers."""
import argparse,json
from pathlib import Path
from collections import defaultdict
p=argparse.ArgumentParser();p.add_argument('stem');args=p.parse_args();stem=args.stem
G={tuple(f):i for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
K={i for i,w,c,m,y in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')) if c==53 and y}
A=defaultdict(set);W={}
for l in open(stem+'_template_m0.txt'):
 if l.startswith('result '):
  t=list(map(int,l.split()[1:9]));W[tuple(t[:7])]=t[7]
  assert 'complete 1 center 1' in l
 if not l.startswith('template '):continue
 t=list(map(int,l.split()[1:]));f=tuple(t[:7]);p,q,r,s,u,dp,de,dz=t[7:15];g=t[15:]
 if G[f] not in K:continue
 if p>q:p,q=q,p;dz^=dp
 if r>s:r,s=s,r;dz^=de
 if (p,q)>(r,s):p,q,r,s=r,s,p,q;dp,de=de,dp
 A[f].add((p,q,r,s,u,dp,de,dz,*g))
with open(stem+'_square_m0.in','w') as f0:
 anc=set()
 for f,Q in A.items():
  print('profile',*f,W[f],len(Q),file=f0)
  for t in sorted(Q):print('central',*t,file=f0);anc.update((t[0],t[2]))
Path(stem+'_square_anchors_m0.in').write_text(''.join(f'pair {x>>16} {x&65535}\n' for x in sorted(anc)))
print('templates',sum(map(len,A.values())),'distinct chosen anchors',len(anc))
