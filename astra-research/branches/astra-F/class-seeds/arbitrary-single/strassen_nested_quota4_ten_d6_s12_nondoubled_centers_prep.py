#!/usr/bin/env python3
from collections import Counter,defaultdict
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota4_ten_d6_s12'
J=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.map.json'))
Fm=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in Fm[8:]]
Code=[list(map(int,l.split()))[6:16] for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
live=defaultdict(set)
for i,w,c,m,u in (map(int,l.split()) for l in open(N+'_incidence_embed_literal_pair_m0.txt')):
 if u and c in (193,198):live[i].add(c)
def linear(A,x):return xor(A[i] for i in bits(x))
GK=[list(map(int,l.split())) for l in open('strassen_nested_inner_output_kernel_m0.in').read().splitlines()[1:]]
I={tuple(sorted(g)):i for i,g in enumerate(G)}
perms=[[I[tuple(sorted((linear(k[:4],a),linear(k[4:],b),c) for a,b,c in g))] for g in G] for k in GK]
assert len(perms)==6 and all(sorted(p)==list(range(36)) for p in perms)
def trans(g,p,nd):return sum((p[(g>>(6*x)&63)-1]+1)<<(6*x) for x in range(2*nd+1))


JA={int(i):P for i,P in json.load(open(N+'_incidence_embed_atomic_m0.map.json')).items()}
J2=json.load(open(N+'_incidence_embed_literal_pair_m0.map.json'))
C0=defaultdict(set)
for r in sorted(live):
 row,q,i,gates,cs,one,pairs=J2[r];assert live[r]<=set(cs)
 q0,i0,Z,A3,GG=JA[row];assert q==q0 and i==i0
 md=tuple(J[i][2])
 for g in gates:
  for c in live[r]:C0[q,g,md].add((c,Z,A3))
reps=[]
for (q,g,md),V in sorted(C0.items()):
 imgs={trans(g,p,len(md)) for p in perms}
 assert all(C0[q,h,md]==V for h in imgs)
 if g==min(imgs):reps.append((q,g,md,V))
print('exact nondoubled gauge census',len(C0),'kernel orbits',len(reps),flush=True)
with open(N+'_nondoubled_centers_m0.in','w') as Out:
 for q,g,md,V in reps:
  for c,Z,A3 in sorted(V):
   assert Z.bit_count()<=2 and c in (193,198)
   print(q,g,c,len(md),*md,Z,A3,file=Out)
