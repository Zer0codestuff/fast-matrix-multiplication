#!/usr/bin/env python3
"""Rank-four quotient codes, exactly nine nonzero columns and at most one duplicate, modulo GL4."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import bits, xor, rank
G=set();T=[(1,2,4,8)];G.update(T)
gens=[(2,1,4,8),(1,4,2,8),(1,2,8,4),(3,2,4,8)]
def action(v,b):return xor(b[i] for i in bits(v))
for x in T:
 for s in gens:
  y=tuple(action(i,s) for i in x)
  if y not in G:G.add(y);T.append(y)
assert len(G)==20160
images=[[action(i,g) for i in range(16)] for g in gens]
A={x for x in combinations(range(1,16),9) if rank(x)==4}
for u in combinations(range(1,16),8):
 if rank(u)==4:
  for x in u:A.add(tuple(sorted((*u,x))))
rem=set(A);O=[]
for p in sorted(A):
 if p not in rem:continue
 Q=[p];S={p}
 for q in Q:
  for g in images:
   t=tuple(sorted(g[x] for x in q))
   if t not in S:Q.append(t);S.add(t)
 assert S<=A and 20160%len(S)==0
 rem.difference_update(S)
 U=[v for v in range(512) if not xor(p[i] for i in bits(v))]
 assert len(U)==32
 L=[]
 for u in sorted(U,key=lambda x:(x.bit_count(),x)):
  if rank(L+[u])>len(L):L.append(u)
 assert len(L)==5
 O.append({'quotient':p,'orbit':len(S),'occupancy':tuple(sorted(Counter(p).values(),reverse=True)),
           'formal_image_basis':L,'weight2':[v for v in U if v.bit_count()==2],'weight3':[v for v in U if v.bit_count()==3]})
assert not rem
print('parity multisets',len(A),'orbits',len(O),'low word histogram',dict(Counter((len(x['weight2']),len(x['weight3'])) for x in O)))
Path('strassen_nested_quota4_nine_full_codes.json').write_text(json.dumps({'total':len(A),'orbits':O},separators=(',',':'))+'\n')
