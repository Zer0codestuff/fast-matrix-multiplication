#!/usr/bin/env python3
import json
from pathlib import Path
from itertools import permutations
from strassen_nested_quota4_nine_code_sat import xor,bits
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];T=D[17]['weight3'];B=D[17]['formal_image_basis'];Q=D[17]['quotient'];R=[u for u in range(512) if not xor(Q[j] for j in bits(u))];assert T==B[:4] and B[4]==170 and len(R)==32
for p in permutations(range(4)):
 h=[0]+[1+2*j+k for j in p for k in range(2)]
 assert all(not xor(Q[h[j]] for j in bits(u)) for u in R)
for v in range(16):
 if v.bit_count()%2:continue
 h=[0]+[1+2*j+(k^(v>>j&1)) for j in range(4) for k in range(2)]
 assert all(not xor(Q[h[j]] for j in bits(u)) for u in R)
 assert all(sum(1<<h[i] for i in bits(u))==u for u in T)
 assert sum(1<<h[i] for i in bits(B[4]))==B[4]^xor(T[j] for j in bits(v))
A=json.load(open('strassen_nested_quota4_nine_code17_network_gauge_maps_canonical_m0.json'));C={}
for r in A:
 V=[]
 for z in r[-1]:
  p=[(z>>(5*j))&31 for j in range(4)];assert p==sorted(p)
  if z not in C:
   S={xor(p[j] for j in bits(w)) for w in range(16)};assert len(S)==16
   E={xor(p[j] for j in bits(w)) for w in range(16) if not w.bit_count()%2};assert len(E)==8
   Y={min(q^e for e in E) for q in range(32) if q not in S};assert len(Y)==2
   C[z]=[z|(q<<20) for q in sorted(Y)]
  V.extend(C[z])
 assert len(V)==2*len(r[-1]);r[-1]=sorted(V)
Path('strassen_nested_quota4_nine_code17_network_gauge_maps_even_canonical_m0.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
print('exact every-allowed orbit coverage:',len(A),'gauge rows,',sum(len(r[-1]) for r in A),'full map representatives')
