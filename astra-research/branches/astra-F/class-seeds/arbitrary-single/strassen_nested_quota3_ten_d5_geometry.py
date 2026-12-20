#!/usr/bin/env python3
"""All eleven-slot omitted-output footprints of rank five, all inner gauges."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from strassen_nested_quota3_anchor_orbits import lin,act,bits
from strassen_nested_quota4_nine_code_sat import kron
P=Path('.')
W=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=W[:7];G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in W[8:]];O=[c for a,b,c in F];IG=[{z for a,b,z in g} for g in G]
J=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'));D=J['orbits'];O0=tuple(range(7));Id=(1,2,4,8)
I={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
T0=[(tuple(p),Id) for p in J['outer']]
for l in Path('strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
 t=list(map(int,l.split()));A,B=t[:4],t[4:];p={0:0}
 for g in G:
  W=[(act(a,A),act(b,B),c) for a,b,c in g];U={(a,b):c for a,b,c in G[I[frozenset((a,b) for a,b,c in W)]]}
  for a,b,c in W:
   assert p.get(c,U[a,b])==U[a,b];p[c]=U[a,b]
 A0=tuple(p[1<<i] for i in range(4));assert [act(i,A0) for i in range(16)]==[p[i] for i in range(16)]
 T0.append((O0,A0))
R=[(l,(1<<u)|(1<<v)|(1<<(u^v))) for l in combinations(range(7),3) if not O[l[0]]^O[l[1]]^O[l[2]] for u,v in combinations(range(1,16),2) if u^v>v];assert len(R)==105
S=set();events=0
for f,w,r,s in D:
 C={0}
 for e,m in enumerate(f):
  for v in bits(m):C|={x^kron(O[e],v) for x in C}
 assert len(C)==32
 for e,m in enumerate(f):
  p=set(bits(m));V=set().union(*(g for g in IG if p<=g))
  for v in V-p:
   if kron(O[e],v) not in C:continue
   x=list(f);x[e]|=1<<v;S.add(tuple(x));events+=w
assert len(S)==17
reps=[];Z=Counter()
while S:
 seed=min(S);known={seed};Q=[seed]
 for f in Q:
  for p,g in T0:
   out=[0]*7
   for e,m in enumerate(f):out[p[e]]=sum(1<<act(a,g) for a in bits(m))
   x=tuple(out)
   if x not in known:known.add(x);Q.append(x)
 S-=known
 z=max(sum((seed[e]&p).bit_count() for e in l) for l,p in R)
 assert all(max(sum((x[e]&p).bit_count() for e in l) for l,p in R)==z for x in known)
 reps.append((seed,len(known),z));Z[z]+=len(known)
assert events==11*sum(Z.values())
print('exact deletion-double-count',events)
print('eleven-slot rank-five orbit reps',len(reps),'physical/count rectangle distribution',sum(Z.values()),dict(Z))
Path('strassen_nested_quota3_ten_d5_geometry_m0.json').write_text(json.dumps(reps,separators=(',',':'))+'\n')
Path('strassen_nested_quota3_ten_d5_geometry_m0.in').write_text(''.join(' '.join(map(str,(*f,w)))+'\n' for f,w,d in reps))
