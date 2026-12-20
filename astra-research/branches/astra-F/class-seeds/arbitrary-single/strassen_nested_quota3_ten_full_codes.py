#!/usr/bin/env python3
"""Rank-three quotient codes with ten nonzero columns, exact up to GL(3,2) and permutations."""
from itertools import combinations_with_replacement
from collections import Counter
import json
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import bits, xor, rank
G=set();T=[(1,2,4)];G.update(T)
def action(v,b):return xor(b[i] for i in bits(v))
for x in T:
 for s in [(2,1,4),(1,4,2),(3,2,4)]:
  y=tuple(action(i,s) for i in x)
  if y not in G:G.add(y);T.append(y)
assert len(G)==168
A={x for x in combinations_with_replacement(range(1,8),10) if rank(x)==3 and max(Counter(x).values())<=3}
rem=set(A);O=[]
while rem:
 p=min(rem)
 orbit={tuple(sorted(action(v,g) for v in p)) for g in G}
 assert orbit<=A and 168%len(orbit)==0
 rem.difference_update(orbit)
 U=[v for v in range(1024) if not xor(p[i] for i in bits(v))]
 assert len(U)==128
 L=[];low=[]
 for r in (2,3,4):
  low.extend(v for v in U if v.bit_count()==r)
 for u in sorted(U,key=lambda x:(x.bit_count(),x)):
  if rank(L+[u])>len(L):L.append(u)
 assert len(L)==7
 O.append({'quotient':p,'orbit':len(orbit),'occupancy':tuple(sorted(Counter(p).values(),reverse=True)),'formal_image_basis':L,
           'weight2':[v for v in low if v.bit_count()==2],'weight3':[v for v in low if v.bit_count()==3],'weight4':[v for v in low if v.bit_count()==4]})
print('pure parity multisets',len(A),'orbits',len(O))
print('orbit sizes by number of labels',dict(Counter(len(x['occupancy']) for x in O)))
Path('strassen_nested_quota3_ten_full_codes_m0.json').write_text(json.dumps({'total':len(A),'orbits':O},separators=(',',':'))+'\n')
