#!/usr/bin/env python3
"""Finite arbitrary class assignment and cover-envelope tests; no asymptotic stats."""
from collections import defaultdict, Counter, deque
from itertools import product
import json, random
from pathlib import Path
rng=random.Random(6099063)
D=3;G=2;B=4;Q=8;P=2
s=Counter()
palette=[{(a,x):tuple(rng.sample(range(D),D)) for a,x in product(range(Q),repeat=2)} for _ in range(P)]
steps=[(0,0),(1,0),(1,1),(0,1)];e0=steps[-1];forced=(1,2,0)
for tab in palette:
 last=[-1]*D
 for i in range(D):
  p=i
  for j,key in enumerate(steps[:-1]):
   x=tab[key];p=x.index(p) if j==1 else x[p]
  last[forced[i]]=p
 tab[e0]=tuple(last)
union=Counter(((a,i),(x,tab[a,x][i])) for tab in palette for a,x,i in product(range(Q),range(Q),range(D)) if (a,x)!=e0)
triples=list(product(range(Q//B),range(Q//B),range(G)))
assert len(triples)==8
V=tuple(product(range(Q),range(D),range(G)))
for bits in product(range(P),repeat=len(triples)):
 chi=dict(zip(triples,bits));adj=defaultdict(list);edges=[];fiber=defaultdict(list)
 for a,x,i,g in product(range(Q),range(Q),range(D),range(G)):
  I,J=a//B,x//B;c=chi[I,J,g];j=palette[c][a,x][i];η=g^int((I,J)==(1,1))
  l=(a,i,g);r=(x,j,η)
  assert (r not in adj[0,l]);adj[0,l].append(r);adj[1,r].append(l)
  edges.append((l,r));fiber[l[:2],r[:2]].append((g,η))
 assert len(edges)==Q**2*D*G
 assert all(len(adj[side,v])==Q for side in range(2) for v in V)
 q=deque([(0,(0,0,0))]);vis=set(q)
 while q:
  side,v=q.popleft()
  for w in adj[side,v]:
   t=(1-side,w)
   if t not in vis:vis.add(t);q.append(t)
 assert len(vis)==2*len(V)
 for (l,r),gs in fiber.items():
  assert len({g for g,_ in gs})==len({h for _,h in gs})==len(gs)
  if (l[0],r[0])!=e0: assert (l,r) in union
  s['partial_fiber_matchings']+=1
 for _ in range(12):
  A=set(rng.sample(V,rng.randrange(len(V)+1)));B0=set(rng.sample(V,rng.randrange(len(V)+1)))
  al=Counter(l[:2] for l in A);br=Counter(r[:2] for r in B0)
  cnt=sum(l in A and r in B0 for l,r in edges if (l[0],r[0])!=e0)
  e_special=sum(l in A and r in B0 for l,r in edges if (l[0],r[0])==e0)
  thick=sum(min(al[l],br[r])*mult for (l,r),mult in union.items())
  layers=sum(sum(mult for (l,r),mult in union.items() if al[l]>=t and br[r]>=t) for t in range(1,G+1))
  assert cnt<=thick==layers and e_special<=min(sum(l[0]==e0[0] for l in A),sum(r[0]==e0[1] for r in B0))
  s['layer_cake_rectangles']+=1
 # Asymptotic algorithm batches each macro pair by selected class,
 # here pad to G=2 so every odd class demonstrates a padded column.
 batches=[]
 for I,J in product(range(Q//B),repeat=2):
  for c in range(P):
   group=[g for g in range(G) if chi[I,J,g]==c]
   if group:batches.append((I,J,c,group+[None]*(G-len(group))))
 owned=set()
 for I,J,c,batch in batches:
  for g in batch:
   if g is None:s['zero_filtered_columns']+=1;continue
   for a,x,i in product(range(I*B,(I+1)*B),range(J*B,(J+1)*B),range(D)):
    l=(a,i,g);r=(x,palette[c][a,x][i],g^int((I,J)==(1,1)));assert (l,r) not in owned and r in adj[0,l]
    owned.add((l,r))
 assert owned==set(edges)
 s['verified_owned_edges']+=len(owned);s['adversarial_assignments']+=1
s['quotient_tables']=P;s['sheet_count']=G;s['field_tags']=D
out=Path(__file__).with_name('DENSE-TILE-ADVERSARIAL-PATTERN-PALETTE-REPLAY.json')
out.write_text(json.dumps(s,indent=2)+'\n');print(s)
