#!/usr/bin/env python3
"""Find/falsify mod4-liftability of zero packets by independent bitset elimination."""
from pathlib import Path
from prepare_and_replay import seeds,read,bits,outer,pieces
def mm(d):return [(1<<(i*d+j),1<<(j*d+k),1<<(k*d+i)) for i in range(d) for j in range(d) for k in range(d)]
import json
def base(g):
 B={}
 for v in g:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def mod(B,X):
 for i,v in sorted(B.items(),reverse=True):
  if X>>i&1:X^=v
 return X
def rawF(terms):
 lo,hi=0,0
 for t in terms:
  x=outer(*t);hi^=lo&x;lo^=x
 return lo,hi
def tangent(terms):
 for t in terms:
  for a in range(3):
   for j in range(16):
    v=list(t);v[a]=1<<j;yield outer(*v)
def test(terms):
 L,H=rawF(terms);assert not L
 B=base(tangent(terms))
 z=mod(B,H)
 if not z:return {'j_rank':len(B),'liftable':True}
 k=z.bit_length()-1;phi=0
 # Lift the dual of the quotient pivot using its elementary coordinate recurrence.
 for i in range(4096):
  if i not in B:phi|=(1<<i) if i==k else 0
  elif (B[i]&phi).bit_count()%2:phi|=1<<i
 assert (phi&H).bit_count()%2==1 and not any((phi&u).bit_count()%2 for u in tangent(terms))
 L=min((pieces(phi,a) for a in range(3)),key=len)
 K=0
 for v in L:K^=outer(*v)
 assert K==phi
 return {'j_rank':len(B),'liftable':False,'dual_rows':list(bits(phi)),'cp_terms':L}
path=Path(__file__).resolve().parent
F={k:read(p) for k,p,_ in seeds}
S=[(9,9,9),(1,10,12),(10,12,1),(5,3,8),(8,5,3),(3,8,5),(12,1,10)]
def kk(a,b):return sum(1<<(4*(2*(i//2)+j//2)+2*(i%2)+j%2) for i in bits(a) for j in bits(b))
Str=[tuple(kk(a,b) for a,b in zip(u,v)) for u in S for v in S]
classic=mm(4)
T=rawF(classic)[0]
assert rawF(Str)[0]==T
out={}
from itertools import combinations
for k,F0 in F.items():
 for j,G in (('classic',classic),('strassen2',Str)):
  out[k+'+'+j]=test(F0+G)
for a,b in combinations(F,2):out[a+'+'+b]=test(F[a]+F[b])
(path/'common_dual_tests_result.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
for k,u in out.items():print(k,u['j_rank'],u['liftable'],len(u.get('dual_rows',())),len(u.get('cp_terms',())))
