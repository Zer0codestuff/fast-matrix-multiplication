#!/usr/bin/env python3
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
Q='strassen_nested_quota5_ten_complete_codes'
N='strassen_nested_quota5_ten_d5_s11'
C=[list(map(int,l.split()))[7:17] for l in open(Q+'_m0.txt').read().splitlines()[1:]]
I={u:c for c,u in (map(int,l.split()) for l in open(Q+'_alias_m0.txt'))}
assert len(I)==4466 and set(I.values())==set(range(422))
H=[tuple(xor(1<<p[j] for j in bits(u)) for u in range(32)) for p in permutations(range(5))]
def classify(Q):
 B=[0];X=[]
 for a in Q:
  if a in B:continue
  B+=[a^b for b in B];X.append(a)
 assert len(B)==32
 # Remove one fixed occurrence of every selected basis element.
 k=Q[:]
 for x in X:k.remove(x)
 T=[B.index(a) for a in k];assert len(T)==5
 v=min(sum((x<<(5*j)) for j,x in enumerate(reversed(sorted(e[a] for a in T)))) for e in H)
 return I[v]
for c,a in enumerate(C):assert classify(a)==c
AA=defaultdict(set) if False else {}
for q,c in json.load(open(N+'_frontier_m0.json'))['remaining']:AA.setdefault(q,set()).add(c)
R={};Hist=Counter();H0=Counter()
for q,S in AA.items():
 R[q]={}
 for c in sorted(S):
  A=C[c];no=[]
  for i,j in combinations(range(10),2):
   z=A[i]^A[j]
   if not z:no.append((i,j,None,None,'sameclass'))
   else:
    B=A[:];B[i]=z;u=classify(B)
    B=A[:];B[j]=z;v=classify(B)
    if min(u,v)<c or u not in S or v not in S:no.append((i,j,u,v,'excluded' if u not in S or v not in S else 'minimal'))
  R[q][c]=no;Hist[len(no)]+=1;H0[sum(t[4]!='minimal' for t in no)]+=1
print('pair-of-factor cuts histogram in current frontier',sorted(Hist.items()),'unconditional only',sorted(H0.items()))
Path(N+'_flip_cuts_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
