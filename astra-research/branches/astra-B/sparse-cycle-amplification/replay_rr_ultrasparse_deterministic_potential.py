#!/usr/bin/env python3
"""Exhaustive exact potential on a tagged 6-cycle, independent of geometry code."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb
from pathlib import Path
import json
rt=Path(__file__).parent
D=2; w=1; z=1+D//w;N=12
G=list(permutations(range(D)))
cycle=[(0,0),(1,0),(1,1),(2,1),(2,2),(0,2)]
def hol(p):
 s=[]
 for c in range(D):
  for i,q in enumerate(p):c=q[c] if i%2==0 else q.index(c)
  s.append(c)
 return tuple(s)
def fall(a,k):
 q=1
 for x in range(k):q*=a-x
 return q
mgf={(l,r):sum((Q(comb(l,k)*fall(r,k)*(z-1)**k,fall(D,k)) for k in range(min(l,r)+1)),Q(0))
     for l,r in product(range(D+1),repeat=2)}
rect=[]
for left,right in product(range(1,1<<6),repeat=2):
 A=left.bit_count();B=right.bit_count()
 den=3**((A*B+w-1)//w)*N**(8*(A+B))
 data=[]
 for i,j in cycle:
  l=(left>>(D*i))&3;r=(right>>(D*j))&3
  xs=[sum((l>>c&1)*(r>>p[c]&1) for c in range(D)) for p in G]
  avg=mgf[l.bit_count(),r.bit_count()]
  assert avg==sum((Q(z**x,D) for x in xs),Q(0)) # D!=|S_D| would use len(G); D=2.
  data.append((tuple(xs),avg))
 rect.append((den,data))
assert len(rect)==3969
def score(p):
 h=Q(D-1,D) if len(p)<6 else Q(hol([G[i] for i in p])==tuple(range(D)))
 for den,rows in rect:
  v=Q(1,den)
  for i,(xs,avg) in enumerate(rows):
   v*=z**xs[p[i]] if i<len(p) else avg
  h+=v
 return h
prev=score(());p=()
assert prev<1
num_bits=[]
for i in range(6):
 scores=[score((*p,j)) for j in range(len(G))]
 assert sum(scores,Q(0))/len(G)==prev
 k=min(range(len(G)),key=lambda j:scores[j])
 p=(*p,k);assert scores[k]<=prev
 prev=scores[k];num_bits.append(prev.numerator.bit_length())
assert hol([G[i] for i in p])==(1,0)
for den,rows in rect:
 e=sum(v[0][p[i]] for i,v in enumerate(rows))
 assert z**e<den
result=dict(rectangles=len(rect),degree=D,greedy_order=list(p),final_holonomy=list(hol([G[i] for i in p])),
            exact_averaging_checks=6,final_potential_numerator_bits=prev.numerator.bit_length(),
            final_potential_denominator_bits=prev.denominator.bit_length(),max_potential_numerator_bits=max(num_bits))
print(result)
(rt/'RR-SUNIT-ULTRASPARSE-DETERMINISTIC-SETUP-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
