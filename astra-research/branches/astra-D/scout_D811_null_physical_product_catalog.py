#!/usr/bin/env python3
"""Catalog prefilter: exact rational A_i B_j=0 for common selected cohorts."""
from pathlib import Path
from itertools import product
from math import lcm
import collections,json,sys,numpy as np
from audit_D38_multilevel_outer_flags import read_atom

DB=json.load(open('../../../.local/ref/renew/solven.json'))['schemes']
cap=int(sys.argv[1]) if len(sys.argv)>1 else 8
E=[(i,x) for i,x in enumerate(DB) if 'Q' in x['fields'] and max(x['format'])<=cap
   and x.get('multiplications') and x.get('elements')]
print(len(E),'seed candidates',flush=True)
def arr(G):
 ans=[]
 for M in G:
  D=lcm(*(int(v.q) for v in M))
  I=[int(v*D) for v in M]
  if max(map(abs,I),default=0)>10**7:raise ValueError('large exact integers')
  ans.append(np.array(I,dtype='int64').reshape(M.rows,M.cols))
 return np.array(ans)
def clique(adj):
 best=[]
 def fn(lst,P):
  nonlocal best
  if len(P)+len(lst)<=len(best):return
  if len(lst)>len(best):best=lst.copy()
  while len(P)+len(lst)>len(best):
   i=P.pop();fn(lst+[i],[j for j in P if adj[i,j]])
 fn([],list(range(len(adj))))
 return best
best=[]
fail=collections.Counter()
for i,x in E:
 try:
  T=read_atom(x['format'],x)
  if len(T)!=x['rank']:raise ValueError('bad rank')
  As=[arr(U) for U in zip(*T)]
  z=[]
  for j in range(3):
   a,b=As[j],As[(j+1)%3]
   r=np.nonzero(np.all((a@b)==0,axis=(1,2)))[0]
   adj=np.all((a[r,None]@b[None,r])==0,axis=(2,3))
   adj=adj&adj.T
   S=sorted(map(int,r[clique(adj)]))
   z.append((len(r),len(S),S))
  c=max(q[1] for q in z)
  if c:best.append((i,x['format'],x['rank'],z,x.get('file'),c))
 except Exception as e:fail[type(e).__name__+': '+str(e)[:70]]+=1
o={'catalog_candidates':len(E),'max_axes':cap,'failure_counts':dict(fail),'positive':sorted(best,key=lambda q:(q[-1]/q[2],q[-1]),reverse=True)}
Path(f'scout-D811-null-physical-product-catalog-cap{cap}.json').write_text(json.dumps(o,indent=2)+'\n')
print('successful positive:',len(best),'failures',sum(fail.values()),flush=True)
for q in o['positive'][:12]:print(q,flush=True)
