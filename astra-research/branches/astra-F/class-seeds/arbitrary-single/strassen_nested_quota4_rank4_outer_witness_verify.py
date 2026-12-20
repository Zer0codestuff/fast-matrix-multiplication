#!/usr/bin/env python3
"""Verify attainable skyline by direct 16×16 assembly and independent binary ranks."""
import json
from itertools import product
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
def mul(U,V):return xor(((V>>(4*(j%4)))&15)<<(4*(j//4)) for j in bits(U))
def rr(U):return rank((U>>(4*j))&15 for j in range(4))
W={xor(dy(*D[j][:2]) for j in bits(u)):u for u in range(128)}
assert len(W)==128
pairs=[]
for F in ['invertible_witness','singular_witness_r3']:
 for l in open(f'strassen_nested_quota4_rank4_outer_{F}_m0.txt'):
  if l.startswith('witness '):
   z=list(map(int,l.split()[1:]));assert len(z)==8;pairs.append((z[:4],z[4:]))
for a,b,c in D:
 U=[dy(a,1<<j) for j in range(4)]
 V=[dy(1<<j,b) for j in range(4)]
 pairs.append((U,V))
R={}
for U,V in pairs:
 X=[0]*16;Z=[0]*7
 for i,j in product(range(4),repeat=2):
  T=mul(U[i],V[j])
  for k in range(4):X[4*i+k]|=((T>>(4*k))&15)<<(4*j)
  for e in bits(W[T]):Z[e]|=1<<(4*i+j)
 assert rank(X)==4
 p=tuple(rr(z) for z in Z)
 R[p]={'left_slices':U,'right_transposed_slices':V,'inner_blocks':Z}
E=json.load(open('strassen_nested_quota4_rank4_outer_profile_union_m0.json'))
A={tuple(p) for p in E['rank4_exact_maximal']}
assert A<=set(R) and all(any(all(a<=b for a,b in zip(p,q)) for q in A) for p in R)
R={p:R[p] for p in A}
Path('strassen_nested_quota4_rank4_outer_witness_verify_m0.json').write_text(json.dumps([{'profile':p,**v} for p,v in sorted(R.items())],separators=(',',':'))+'\n')
print('direct rank4 witnesses',len(R),'all maximal profiles exact')
