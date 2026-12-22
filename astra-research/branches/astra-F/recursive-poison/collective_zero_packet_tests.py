#!/usr/bin/env python3
"""Find/falsify mod4-liftability of zero packets by independent bitset elimination."""
from pathlib import Path
from prepare_and_replay import seeds,read,bits,outer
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
 # dual functional is the coefficient of basis-free bit k after elimination.
 for i in range(4096):
  if mod(B,1<<i)>>k&1:phi|=1<<i
 assert (phi&H).bit_count()%2==1 and not any((phi&u).bit_count()%2 for u in tangent(terms))
 return {'j_rank':len(B),'liftable':False,'dual_rows':list(bits(phi))}
path=Path(__file__).resolve().parent
F={k:read(p) for k,p,_ in seeds}
from itertools import combinations
out={}
for k,F0 in F.items():out[k+'+classic']=test(F0+mm(4))
for a,b in combinations(F,2):out[a+'+'+b]=test(F[a]+F[b])
(path/'collective_zero_packet_tests_result.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
for k,u in out.items():print(k,u['j_rank'],u['liftable'],len(u.get('dual_rows',())))
