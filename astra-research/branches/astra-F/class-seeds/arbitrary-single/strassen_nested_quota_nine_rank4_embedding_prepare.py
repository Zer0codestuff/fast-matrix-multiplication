#!/usr/bin/env python3
"""Rank-four covariance filters, for the q3 full-rank and q4 first-nine pair-label codes."""
import json
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import xor,bits
for q,d in [(4,5),(3,6)]:
 stem='strassen_nested_quota3_nine_d6' if q==3 else 'strassen_nested_quota4_nine'
 C=json.load(open(f'strassen_nested_quota{q}_nine_full_codes.json'))['orbits']
 F={tuple(f):(g,w) for g,f,w,h,s in json.load(open(stem.replace('strassen_nested_quota3_nine_d6','strassen_nested_quota3_nine_d6_filtered')+'_geometry_m0.json'))['orbits']}
 R=Path(f'strassen_nested_quota3_nine_d{d}')
 A={tuple(f):m for f,w,m in json.load(open(str(R)+'_rank3_outer_incidence_bound.json'))['orbits']}
 Q={tuple(f):m for f,w,m in json.load(open(str(R)+'_rank4_outer_incidence_bound.json'))['orbits']}
 L={tuple(t[:7]):t[12] for t in (list(map(int,l.split())) for l in open(str(R)+'_rank2_incidence_m0.txt'))}
 assert all(not A[f]&~Q[f] and not L[f]&~A[f] for f in F)
 K=[i for i,c in enumerate(C) if (q==4 or max(c['occupancy'])==2)
    and all(any(v>>j&1 for v in c['formal_image_basis']) for j in range(9))]
 with open(stem+'_incidence_embeddings_rank4_m0.in','w') as f0:
  print(len(K),file=f0)
  for i in K:
   c=C[i];u,v=c['weight2'],c['weight3']
   w=[t for t in range(512) if t.bit_count()==4 and not xor(c['quotient'][j] for j in bits(t))]
   print(i,len(c['occupancy']),0,len(u),len(v),len(u)+len(v)+len(w),*c['formal_image_basis'],*u,*v,*w,file=f0)
  for f,(i,w) in F.items():
   if q==3:print(i,w,A[f],Q[f],L[f],file=f0)
   else:print(i,w,A[f],Q[f],L[f].bit_length()-1,0,file=f0)
 print(q,d,len(K),len(F))
