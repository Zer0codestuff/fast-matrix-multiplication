#!/usr/bin/env python3
"""F113 exact native flips after all verified literal-anchor/tile eliminations."""
from pathlib import Path
import json
from itertools import combinations
from collections import Counter,defaultdict
from strassen_nested_quota3_nine_code_utility import bits,xor
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits']
L={(i,c):w for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_gauge_embeddings_m0.txt')) if u}
a={int(i) for i in json.load(open('strassen_nested_quota4_nine_cap_only_rectangular_m0.json'))}
y={(i,c):w for (i,c),w in L.items() if not((1<=c<=9) or (sum(bool(x) for x in G[i][0])==3 and c in (11,12,13)) or (i in a and c==13))}
path=Path('strassen_nested_quota4_nine_tiled_complete_extra_m0.json')
if path.exists():
 for i,c in json.loads(path.read_text()):y.pop((i,c),None)
X={};gs=[(2,1,4,8),(1,4,2,8),(3,2,4,8),(1,2,8,4)]
gs=[tuple(xor(g[j] for j in bits(z)) for z in range(16)) for g in gs]
for i,r in enumerate(D):
 u=tuple(r['quotient']);S=[u];X[u]=i
 for u in S:
  for g in gs:
   v=tuple(sorted(g[z] for z in u))
   if v not in X:X[v]=i;S.append(v)
   else:assert X[v]==i
 assert len(S)==r['orbit']

def cut(Y):
 R={};H=Counter()
 for i,c in sorted(Y):
  u=D[c]['quotient'];v=[]
  for a,b in combinations(range(9),2):
   if u[a]==u[b]:v.append((a,b));continue
   for j in (a,b):
    z=u[:];z[j]=u[a]^u[b];k=X.get(tuple(sorted(z)),-1)
    if (i,k) not in Y:v.append((a,b));break
  H[len(v)]+=1;R.setdefault(i,{})[c]=v
 return H,R
h,Q=cut(y)
print('remaining geometry/code cells',len(y),'weighted',sum(y.values()),'histogram',dict(sorted(h.items())))
counts=Counter(c for i,c in y);weighted=Counter()
for (i,c),r in y.items():weighted[c]+=r
print('per code',dict(sorted(counts.items())),dict(sorted(weighted.items())))
Path('strassen_nested_quota4_nine_tiled_live_m0.json').write_text(json.dumps({'cells':[(i,c,w) for (i,c),w in sorted(y.items())],'cuts':Q,'hist':h},separators=(',',':'))+'\n')
