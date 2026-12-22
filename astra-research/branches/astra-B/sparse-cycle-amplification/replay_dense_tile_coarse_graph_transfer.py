#!/usr/bin/env python3
"""Exact coarse-replacement topology, adversarial gauges and local envelope transfer."""
from collections import Counter,defaultdict,deque
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
R=random.Random(1375681);S=Counter()
B=3;D=2;n=B*D
H={(a,x):tuple(range(D)) for a,x in product(range(B),repeat=2)};H[1,1]=(1,0) # 4-cycle with one swap
Eh=[(a*D+i,x*D+H[a,x][i]) for a,x,i in product(range(B),range(B),range(D))]
assert len(set(Eh))==B*B*D

def bfs(E):
 J=defaultdict(list)
 for a,x in E:u=(0,a);v=(1,x);J[u].append(v);J[v].append(u)
 root=next(iter(J));seen={root};q=deque([root])
 while q:
  for v in J[q.popleft()]:
   if v not in seen:seen.add(v);q.append(v)
 return J,seen
assert len(bfs(Eh)[1])==2*n

def local_cap(a,b,w):return F(a*b,w)+2*(a+b)
# No stochastic inference: an exact toy envelope checked on all local sets.
for A,Bb in product(range(2**n),repeat=2):
 count=sum(bool((A>>a)&1) and bool((Bb>>b)&1) for a,b in Eh)
 assert count<=local_cap(A.bit_count(),Bb.bit_count(),2)
 S['local_envelope_tests']+=1

fixtures=[(5,5,{(j,j) for j in range(5)}|{(j,(j+1)%5) for j in range(5)}),
          (4,5,{(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0),(1,2),(1,3),(2,4)})]
for ml,mr,G in fixtures:
 cg,cvis=bfs(G);assert len(cvis)==ml+mr
 delta=max(map(len,cg.values()));E=[];owner={}
 for I,J in sorted(G):
  # arbitrary deterministic coordinate permutations driven by local degree;
  # change both labels and tags (they do not preserve projected endpoints).
  l=R.sample(range(n),n);r=R.sample(range(n),n)
  for a,b in Eh:
   u=I*n+l[a];v=J*n+r[b];assert (u,v) not in owner
   owner[u,v]=(I,J,a,b);E.append((u,v))
 fg,seen=bfs(E);assert len(seen)==(ml+mr)*n
 for (side,v),neigh in fg.items():assert len(neigh)==B*len(cg[side,v//n])
 n0=len(E);assert n0==len(G)*B*B*D
 for _ in range(1000):
  A=set(R.sample(range(ml*n),R.randrange(ml*n+1)));B0=set(R.sample(range(mr*n),R.randrange(mr*n+1)))
  al=Counter(x//n for x in A);ar=Counter(x//n for x in B0)
  ex=Counter((I,J) for (a,b),(I,J,*_) in owner.items() if a in A and b in B0)
  dense=sum(al[I]*ar[J] for I,J in G);linear=sum(al[I]+ar[J] for I,J in G)
  assert all(ex[I,J]<=local_cap(al[I],ar[J],2) for I,J in G)
  assert dense<=len(A)*len(B0) and linear<=delta*(len(A)+len(B0))
  assert sum(ex.values())<=dense/2+2*linear
  S['physical_rectangles']+=1
 S['whole_graph_edges_owned']+=n0;S['whole_graph_connectivity_vertices']+=len(seen)
 S['coarse_topologies']+=1
Path(__file__).with_name('DENSE-TILE-COARSE-GRAPH-TRANSFER-WIDE-SPARSE-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
