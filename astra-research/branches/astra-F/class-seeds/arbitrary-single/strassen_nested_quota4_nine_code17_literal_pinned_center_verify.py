#!/usr/bin/env python3
import json,collections
from pathlib import Path
D={(i,c):w for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_preF164.json'))['cells'] if c==17}
P='strassen_nested_quota4_nine_triangle_network_'
def read(s):return {tuple(t[:5]):set(t[5:]) for l in open(P+s+'_m0.txt') if (t:=list(map(int,l.split())))}
A={t:q for t,q in read('fourleaf').items() if q};B=read('fiveleaf');assert A.keys()==B.keys() and all(q<=A[k] for k,q in B.items());assert sum(map(len,A.values()))==13914 and sum(map(len,B.values()))==13788
C={}
for l in open('strassen_nested_quota4_nine_code17_literal_pinned_center_m0.in'):
 t=list(map(int,l.split()));k=(t[0],*t[11:14],17);r=set(t[15:]);assert len(r)==t[14] and k not in C;C[k]=r
Z={}
for l in open('strassen_nested_quota4_nine_code17_literal_pinned_center_m0.txt'):
 i,a,b,c,*q=map(int,l.split());k=(i,a,b,c,17);assert k not in Z;Z[k]=set(q)
J={k:{sum(1<<(z>>(5*r)&31) for r in range(4)) for z in W} for k,W in B.items() if W}
assert J==C and C.keys()==Z.keys() and not any(Z.values())
assert 'incomplete 0' in Path('strassen_nested_quota4_nine_code17_literal_pinned_center_m0.log').read_text()
assert {k[0] for k,q in A.items() if q}=={i for i,c in D}
R=collections.Counter();S=collections.Counter()
for (i,*_),q in A.items():R[i]+=len(q)
for (i,*_),q in C.items():S[i]+=len(q)
print('cells entirely closed in five-leaf stage',sorted((i,w) for (i,c),w in D.items() if not S[i]))
print('remaining gauge-map rows proved exact physical-center negatives',len(C),sum(S.values()),'cells',sorted((i,D[i,17]) for i in S))
print('all residual code17 geometry cells',len(D),'weighted',sum(D.values()),'zero survivors')
Path(P+'literal_star_closed_m0.json').write_text(json.dumps(sorted(D),separators=(',',':'))+'\n')
