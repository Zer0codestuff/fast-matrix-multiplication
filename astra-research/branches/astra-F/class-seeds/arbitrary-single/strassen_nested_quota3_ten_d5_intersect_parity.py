#!/usr/bin/env python3
"""Intersect the exact augmented full-rectangle packing with true-quotient embeddings."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import permutations
import json
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
Q=json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits']
GL=[p for p in permutations(range(1,8),3) if rank(p)==3];assert len(GL)==168
Act=[tuple(xor(p[j] for j in bits(x)) for x in range(8)) for p in GL]
R={}
for i,C in enumerate(Q):
 for L in Act:
  q=tuple(sorted(L[x] for x in C['quotient']))
  assert R.get(q,i)==i;R[q]=i
X={}
J=list(map(str.split,open('strassen_nested_quota3_ten_rank5_full_rectangle_parity_checked_m0.txt')));assert len(J)==119
for k,l in enumerate(J):
 _,a,b,*v=map(int,l);assert len(v)==10
 q=tuple(sorted(x&7 for x in v));assert 0 not in q
 # Multisets with a bucket of size four or more are outside F81 minimality.
 X[k]=R.get(q)
P=json.load(open('strassen_nested_quota3_ten_d5_rectangle_colored_pack_m0.survivors.json'));assert set(map(int,P))=={0,2,3,4}
W={(int(i),j,X[k]) for i,L in P.items() for j,k in L if X[k] is not None}
A=json.load(open('strassen_nested_quota3_ten_d5_gauged_augmentations_m0.json'))
mapj={i:[j for j,(u,h) in enumerate(o[-1]) if h] for i,o in enumerate(A)}
Z=[];N=Counter();prior=0
for i,j,w,m,n in (map(int,l.split()) for l in open('strassen_nested_quota3_ten_d5_s11_embeddings_m0.txt')):
 actual=mapj[i][j];V=[]
 for c in bits(m):
  prior+=1
  if str(i) not in P or (i,actual,c) in W: V.append(c);N[i]+=1
 if V:Z.append((i,j,actual,w,V))
assert prior==15291
print('parity orbits with q3-minimal cap3',sum(v is not None for v in X.values()),'prior cells',prior,'combined cells',sum(N.values()),'geometry-coded chart counts',dict(N))
Path('strassen_nested_quota3_ten_d5_rectangle_intersect_parity_m0.json').write_text(json.dumps({'charts':Z,'prior_cells':prior,'after_cells':sum(N.values())},separators=(',',':'))+'\n')
