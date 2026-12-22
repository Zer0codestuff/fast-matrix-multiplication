#!/usr/bin/env python3
"""Independent RREF/Burnside census underlying the CP4-6 zero-packet check."""
from collections import Counter
from itertools import product,combinations,permutations,combinations_with_replacement
from math import factorial
from pathlib import Path
import json
P=Path(__file__).resolve().parent
def words(B):
 V=[0]
 for x in B:V += [y^x for y in V]
 return tuple(sorted(V))
def subsets(V):
 s=[0]
 for x in V:s += [y|1<<x for y in s]
 return s
def subspaces(n,d):
 Q=set()
 for p in combinations(range(n),d):
  E=set(p)
  for z in product(*(subsets(j for j in range(i+1,n) if j not in E) for i in p)):
   W=words(v|1<<i for i,v in zip(p,z))
   if any(x.bit_count()==1 for x in W):continue
   assert W not in Q
   Q.add(W)
 return Q
def classes(n):
 D=Counter()
 for p in permutations(range(n)):
  R=set();V=[]
  for i in range(n):
   if i in R:continue
   q=i;k=0
   while q not in R:R.add(q);k+=1;q=p[q]
   V.append(k)
  D[tuple(sorted(V))]+=1
 return D
def bst(C,n):
 start=0;p=[0]*n
 for l in C:
  for j in range(l):p[start+j]=start+(j+1)%l
  start+=l
 return [sum((u>>j&1)<<p[j] for j in range(n)) for u in range(1<<n)]
res={}
for n in (4,5,6):
 S={d:subspaces(n,d) for d in range(1,n-2)}
 C=classes(n);Z={}
 for a,m in C.items():
  F=bst(a,n)
  Z[a]={d:sum(all(F[u] in W for u in W) for W in U) for d,U in S.items()}
 R={}
 for shape in combinations_with_replacement(S,3):
  v=sum(m*Z[a][shape[0]]*Z[a][shape[1]]*Z[a][shape[2]] for a,m in C.items())
  assert v%factorial(n)==0
  R[shape]=v//factorial(n)
 predicted=sum(R.values())
 row=(P/f'zero_packet_exact_rank{n}_orbit_m0.log').read_text().splitlines()[-1].split()
 assert row[:2]==['NO','HIT'] and int(row[5])==predicted,(n,row,predicted)
 res[n]={'codes':{d:len(U) for d,U in S.items()},'shape_orbits':[[list(k),v] for k,v in R.items()],'predicted_crossed_charts':predicted,
         'tested_legal_atoms':int(row[7])}
 print(n,predicted,row)
(P/'zero_packet_independent_burnside_result.json').write_text(json.dumps(res,indent=2)+'\n')
