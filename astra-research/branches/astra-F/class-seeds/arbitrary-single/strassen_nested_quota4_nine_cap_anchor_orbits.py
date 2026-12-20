#!/usr/bin/env python3
"""Literal duplicate-anchor symmetry for cap-only q4,k9; transports all inner gauges."""
from pathlib import Path
from itertools import permutations, product
from collections import Counter,defaultdict
import json
from strassen_nested_quota3_anchor_orbits import lin,act,bits,xor
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=list(map(tuple,D[:7]));G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]];GG=set(G)
Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
H={i:tuple(f) for i,(f,w,d,s) in enumerate(json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'])}
A0=json.load(open('strassen_nested_quota3_eight_geometry_m0.json'))['outer']
Id=(1,2,4,8);O0=tuple(range(7));Gen=[]
for p in A0:
 p=tuple(p)
 if p==O0:continue
 A,B,C=[lin([t[m] for t in F],[F[i][m] for i in p]) for m in range(3)]
 assert [(act(a,A),act(b,B),act(c,C)) for a,b,c in F]==[F[i] for i in p]
 Gen.append((0,p,tuple(A),tuple(B),Id,Id,Id))
for l in Path('strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
 t=list(map(int,l.split()));A,B=t[:4],t[4:];C={0:0}
 for g in G:
  h=[(act(a,A),act(b,B),c) for a,b,c in g]
  i=Ix[frozenset((a,b) for a,b,c in h)]
  L={(a,b):c for a,b,c in G[i]}
  for a,b,c in h:
   v=L[a,b];assert c not in C or C[c]==v;C[c]=v
 assert len(C)==16
 CI=tuple(C[1<<i] for i in range(4))
 assert all(act(i,CI)==C[i] for i in range(16))
 assert {frozenset((act(a,A),act(b,B),act(c,CI)) for a,b,c in g) for g in G}==GG
 Gen.append((0,O0,Id,Id,tuple(A),tuple(B),CI))
for p in permutations(range(7)):
 try:A,B,C=[lin([t[m] for t in F],[F[i][j] for i in p]) for j,m in enumerate((1,0,2))]
 except AssertionError:continue
 assert [(act(b,A),act(a,B),act(c,C)) for a,b,c in F]==[F[i] for i in p]
 assert {frozenset((act(b,A),act(a,B),act(c,C)) for a,b,c in g) for g in G}==GG
 Gen.append((1,p,tuple(A),tuple(B),tuple(A),tuple(B),tuple(C)));break
assert len(Gen)==12

def fmove(s,L,I):
 return xor((act((s>>(4*i))&15,L))<<(4*j) for i in range(4) for j in bits(I[i]))
def move(X,g):
 f,w=X;t,p,A,B,I,J,C=g;fx=[0]*7
 for e,x in enumerate(f):fx[p[e]]=sum(1<<act(a,C) for a in bits(x))
 xy=[(y,x) if t else (x,y) for x,y in w]
 return tuple(fx),tuple(sorted((fmove(x,A,I),fmove(y,B,J)) for x,y in xy))

states={};num=Counter()
for l in open('strassen_nested_quota4_nine_cap_anchors_m0.txt'):
 i,a,b,c,d,p,*g=map(int,l.split());index=num[i];num[i]+=1
 key=(H[i],tuple(sorted(((a,b),(c,d)))))
 assert key not in states
 states[key]=(i,index)
assert len(states)==303
remaining=set(states);coverage=[];count=Counter();reps=[]
while remaining:
 root=min(remaining,key=lambda x:states[x]);Q=[root];dist={root:()}
 for x in Q:
  for h,g in enumerate(Gen):
   z=move(x,g)
   if z not in dist:Q.append(z);dist[z]=dist[x]+(h,)
 assert 2592 % len(Q)==0
 hit=set(dist)&remaining;assert root in hit
 ir,jr=states[root];reps.append((ir,jr));count[len(hit)]+=1
 for z in sorted(hit,key=lambda x:states[x]):
  i,j=states[z];coverage.append((i,j,ir,jr,*dist[z]))
 remaining-=hit
assert len(coverage)==303
print('literal pairs',len(states),'orbit representatives',len(reps),'counts',dict(sorted(Counter(i for i,j in reps).items())),'orbit sizes',dict(count))
Path('strassen_nested_quota4_nine_cap_anchor_orbits_m0.json').write_text(json.dumps({'generators':Gen,'reps':reps,'coverage':coverage},separators=(',',':'))+'\n')
Path('strassen_nested_quota4_nine_cap_anchor_reps_m0.in').write_text(''.join(f'{i} {j}\n' for i,j in reps))
