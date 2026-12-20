#!/usr/bin/env python3
"""A safe outer-rank relaxation for 63 incidence covectors, nine exterior dyads, omitted span six."""
from pathlib import Path
from collections import Counter
import json
P=Path('.')
def bits(x):
 while x:
  q=x&-x;x^=q
  yield q.bit_length()-1
def rank(L):
 B={}
 for a in L:
  while a:
   j=a.bit_length()-1
   if j not in B:B[j]=a;break
   a^=B[j]
 return len(B)
def coords(A):
 B={}
 for x in A:
  y=1<<len(B)
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,y);break
   u,v=B[k];x^=u;y^=v
 def cv(x):
  y=0
  while x:
   u,v=B[x.bit_length()-1];x^=u;y^=v
  return y
 return [cv(a) for a in A]
def dy(a,b):return sum(b<<(4*j) for j in bits(a))
def xor(L):
 x=0
 for a in L:x^=a
 return x
D=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
J=json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))
R=[]
for r in (1,2,3):
 for l in open(f'strassen_nested_quota3_rank3_outer_profile_allranks_r{r}.txt'):
  if l.startswith('rank '):R.append(tuple(map(int,l.split()[1:])))
R=set(R);M={x for x in R if not any(all(a<=b for a,b in zip(x,y)) and x!=y for y in R)}
print('max component profiles',len(R),len(M),flush=True)
rank0={};local={}
for g in G:
 L=[dy(a,b) for a,b,c in g]
 for x in range(128):
  X=xor(L[j] for j in bits(x))
  if X not in rank0:rank0[X]=rank((X>>(4*j))&15 for j in range(4))
  y=rank0[X]
  for q in range(128):
   m=sum(1<<g[j][2] for j in bits(q))
   w=sum(1<<g[j][2] for j in bits(q&x))
   t=(m,w);local[t]=min(local.get(t,9),y)
out=[];cnt=Counter()
for g,f,n,h,sh in J['orbits']:
 O=[(e,p) for e in range(7) for p in bits(f[e])]
 Z=coords([dy(F[e][2],p) for e,p in O])
 A=0
 for v in range(1,64):
  W=[0]*7
  for (e,p),c in zip(O,Z):
   if (v&c).bit_count()%2:W[e]|=1<<p
  D0=[local[t] for t in zip(f,W)]
  if any(all(a<=b for a,b in zip(D0,q)) for q in M):A|=1<<v
 assert A
 out.append([f,n,A])
 cnt[A.bit_count()]+=n
print(dict(cnt))
(P/'strassen_nested_quota3_nine_d6_rank3_outer_incidence_bound.json').write_text(json.dumps({'maximal_rank_profiles':sorted(M),'orbits':out,'by_count':cnt},separators=(',',':'))+'\n')
