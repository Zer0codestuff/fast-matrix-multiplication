#!/usr/bin/env python3
"""The exact elementary-flip obstruction to equal pair factors on a fixed native footprint."""
import json
from pathlib import Path
from itertools import combinations
from collections import Counter
from strassen_nested_quota3_nine_code_utility import bits,xor
H=Path('.')
for q in (3,4):
 stem='strassen_nested_quota3_nine_d6' if q==3 else 'strassen_nested_quota4_nine'
 J=json.load(open(f'strassen_nested_quota{q}_nine_full_codes.json'))['orbits']
 gens=[(2,1,4,8),(1,4,2,8),(3,2,4,8),(1,2,8,4)]
 gens=[g[:q] for g in gens if all(x<(1<<q) for x in g[:q])]
 images=[tuple(xor(g[j] for j in bits(u)) for u in range(1<<q)) for g in gens]
 D={}
 for i,c in enumerate(J):
  v=tuple(c['quotient']);Q=[v];D[v]=i
  for x in Q:
   for g in images:
    y=tuple(sorted(g[z] for z in x))
    if y not in D:D[y]=i;Q.append(y)
    else:assert D[y]==i
  assert len(Q)==c['orbit']
 live={(i,c) for i,w,c,m,y in (list(map(int,l.split())) for l in open(stem+'_incidence_embeddings_m0.txt')) if y
       and all(any(v>>j&1 for v in J[c]['formal_image_basis']) for j in range(9))}
 if q==3:
  triple={(i,c) for i,c,w,y in (list(map(int,l.split())) for l in open(stem+'_gauge_profile_m0.txt')) if y}
  assert len(triple)==51
  live={r for r in live if J[r[1]]['occupancy'][0]==2} | triple
 E={};hist=Counter()
 for i,c in sorted(live):
  D0=J[c]['quotient'];cuts=[]
  for p,r in combinations(range(9),2):
   if D0[p]==D0[r]:cuts.append((p,r));continue
   fail=False
   for j in (p,r):
    z=D0[:];z[j]=D0[p]^D0[r];k=D.get(tuple(sorted(z)),-1)
    if (i,k) not in live:fail=True;break
   if fail:cuts.append((p,r))
  if cuts:E.setdefault(i,{})[c]=cuts
  hist[len(cuts)]+=1
 print('quota',q,'live',len(live),'cuts per cell histogram',dict(sorted(hist.items())))
 if q==3:
  F=[(i,c) for i,c in live if i>30000 and J[c]['occupancy'][0]==3]
  assert len(F)==9 and all(len(E[i][c])==36 for i,c in F)
 (H/(stem+'_flip_cuts_m0.json')).write_text(json.dumps({'hist':hist,'cuts':E},separators=(',',':'))+'\n')
