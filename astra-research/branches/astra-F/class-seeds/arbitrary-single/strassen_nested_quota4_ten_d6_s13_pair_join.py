#!/usr/bin/env python3
"""Exact two-doubled-class compatibility in the last affine-cap code."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')];F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
O={}
for i,(a,b,c) in enumerate(F):
 u=dy(a,b);v=1<<i
 while u:
  j=u.bit_length()-1
  if j not in O:O[j]=(u,v);break
  q,w=O[j];u^=q;v^=w
assert len(O)==7
def reduce(a,b):
 z=dy(a,b);u=0
 for j,(c,v) in sorted(O.items(),reverse=True):
  if z>>j&1:z^=c;u^=v
 return z,u
Outer=[[reduce(a,b) for b in range(16)] for a in range(16)]
M=defaultdict(int)
for j,g in enumerate(G):
 S=[dy(a,b) for a,b,c in g]
 for u in range(128):M[xor(S[j] for j in bits(u))]|=1<<j
@lru_cache(None)
def dyad(p):
 a,b=p;i0=[0]*7;z=[]
 for i,j in product(range(4),repeat=2):
  r,t=Outer[a>>(4*i)&15][b>>(4*j)&15];z.append(r)
  for s in bits(t):i0[s]|=1<<(4*i+j)
 return tuple(z),tuple(i0)
L={};W0={}
for l in open('strassen_nested_quota4_ten_d6_s13_pair_options_m0.txt'):
 t,*x=l.split();x=list(map(int,x))
 if t=='profile':f=tuple(x[:7]);L[f]=defaultdict(list);W0[f]=x[7:]
 else:
  assert t=='pair' and x[5]==0
  a,b,c,d,p,res,*Gm=x
  L[f][p].append(((a,b),(c,d),tuple(Gm)))
A=[]
for f,R in L.items():
 assert len(R)==2 and sum(map(len,R.values()))==W0[f][1]==42
 T=Counter();Y=[]
 for (p,q,g),(u,v,h) in product(*R.values()):
  T['attempts']+=1
  if len({p,q,u,v})!=4:continue
  if any(a==c or b==d for (a,b),(c,d) in product((p,q),(u,v))):continue
  T['factor_distinct']+=1
  B=tuple(a&b for a,b in zip(g,h))
  if not all(B):continue
  T['common_all_gauge']+=1
  r,X=dyad(p);s,V=dyad(u)
  if r!=s:possible=True
  else:possible=any(allow&~M[x^y] for allow,x,y in zip(B,X,V))
  if not possible:continue
  T['distinct_classes']+=1
  Y.append((p,q,u,v,B,tuple(x^y for x,y in zip(r,s))))
 print(f,dict(T))
 A.append((f,dict(T),Y))
Path('strassen_nested_quota4_ten_d6_s13_pair_join_m0.json').write_text(json.dumps(A)+'\n')
