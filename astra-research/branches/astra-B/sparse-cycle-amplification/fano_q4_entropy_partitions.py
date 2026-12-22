#!/usr/bin/env python3
from itertools import product, permutations, combinations
from collections import Counter
import json
from pathlib import Path
rt=Path(__file__).parent
def canon(seq):
 d={}
 return tuple(d.setdefault(v,len(d)) for v in seq)
P=tuple(sorted({canon(p) for p in product(range(4),repeat=4)}))
D=P.index((0,1,2,3))
Z=P.index((0,0,0,0))
R=[tuple(P.index(canon(p[i] for i in perm)) for p in P) for perm in permutations(range(4))]
def rel(p,q):return all(p[a]!=p[b] or q[a]==q[b] for a,b in combinations(range(4),2))
def join(a,b):return P.index(canon(zip(P[a],P[b])))
def meet(a,b):return max((i for i in range(len(P)) if rel(P[a],P[i]) and rel(P[b],P[i])),key=lambda i:len(set(P[i])))
rows=set()
def sparse(coeff):
 W=Counter()
 for i,c in coeff:
  if i!=Z:W[i]+=c
 return tuple(sorted((i,r) for i,r in W.items() if r))
for i,j in product(range(len(P)),repeat=2):
 if i!=j and rel(P[i],P[j]):rows.add(sparse(((i,1),(j,-1))))
 rows.add(sparse(((i,1),(j,1),(join(i,j),-1),(meet(i,j),-1))))
rows=sorted(rows-{()})
H=[tuple(((a if r&1 else 0)^(b if r&2 else 0)^(c if r&4 else 0)) for r in range(1,8)) for a,b,c in product(range(4),repeat=3)]
seen={}
for a,b,c in product(range(len(H)),repeat=3):
 p=tuple(sorted(P.index(canon((0,1^H[a][r],2^H[b][r],3^H[c][r]))) for r in range(7)))
 if p in seen:continue
 seen[p]=(a,b,c)
orbs={}
for p,(a,b,c) in seen.items():
 x=min(tuple(sorted(perm[i] for i in p)) for perm in R)
 orbs.setdefault(x,(a,b,c))
print(len(P),D,Z,len(rows),len(seen),len(orbs))
(rt/"FANO-Q4-ENTROPY-PARTITIONS.json").write_text(json.dumps(dict(partitions=P,discrete=D,zero=Z,rows=rows,profiles=[dict(labels=x) for x in sorted(orbs)]),indent=2)+"\n")
