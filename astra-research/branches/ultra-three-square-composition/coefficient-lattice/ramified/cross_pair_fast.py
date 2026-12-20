#!/usr/bin/env python3
"""Independent faster projected-band scan of distinct native ghost rays."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,combinations
import argparse,json,sys
from pathlib import Path
from quadratic import Span,cols,kernel,carry,seeds,bits,atoms,expand,Q,pol

def audit(T,label):
 J=cols(T);P,K=kernel(J);S=Span()
 for z,x in P.values():S.put(z)
 assert len(K)==139
 R=S.red(carry(T));assert R
 @lru_cache(maxsize=None)
 def band(m,z):
  a,b=[i for i in range(3)if i!=m];s=[256,16,1]
  return tuple(S.red(sum(1<<(s[m]*k+s[a]*i+s[b]*j)for k in bits(z)))for i,j in product(range(16),repeat=2))
 def vec(a,b,x,c,z):
  D=band(c,z);U=[]
  for i in range(16):
   t=0
   for j in bits(x):t^=D[16*i+j if a<b else 16*j+i]
   U.append(t)
  return U
 def raw(a,u,b,v,c,w):
  h=[0]*3;h[a]=u;h[b]=v;h[c]=w
  return atoms(*h)
 def solve(X):
  v=0
  while w:=X&S.mask:
   i=(w&-w).bit_length()-1;x,y=P[i];X^=x;v^=y
  assert not X
  return v
 stats=Counter();H=[]
 for a in range(3):
  b,c=[i for i in range(3)if i!=a];B=defaultdict(list);C=defaultdict(list)
  for i,t in enumerate(T):B[t[b]].append(i);C[t[c]].append(i)
  native={(t[b],t[c])for t in T}
  for v,w in product(sorted(B),sorted(C)):
   if (v,w) in native:continue
   stats['cross_pair_total']+=1
   E=vec(a,b,v,c,w);PP,KU=kernel(E);s=len(KU)
   if not s:continue
   stats[f'nonzero_ghost_fibre_{s}']+=1
   G=Span();U=[];A=[]
   for loc,m,r in [(i,c,w)for i in B[v]]+[(i,b,v)for i in C[w]]:
    u=T[loc][a]
    if G.put(u):
     U.append(u);A.append(r<<(48*loc+16*m))
   g=len(U)
   for u in KU:
    if G.put(u):U.append(u);A.append(solve(raw(a,u,b,v,c,w)))
   assert len(U)==s
   X=Span()
   for y in E:X.put(y)
   if g<s:
    V=[expand(t,len(T))for t in A]
    for i in range(g,s):X.put(S.red(Q(T,V[i])))
    for i,j in combinations(range(s),2):
     if j>=g:X.put(S.red(pol(T,V[i],V[j])))
   for u in U:
    for t in vec(b,a,u,c,w)+vec(c,a,u,b,v):X.put(t)
   if X.red(R)==0:H.append((a,v,w,U))
 print(label,'fast',dict(stats),'candidates',len(H),flush=True)
 return dict(seed=label,stats=dict(stats),surviving_linear_relaxation=H)

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seed');p.add_argument('--data',type=Path);o=p.parse_args()
 Z=[audit(t,n)for n,t,m in seeds()if not o.seed or o.seed==n]
 if o.data:
  with o.data.open('x')as f:json.dump(Z,f,indent=2);f.write('\n')
if __name__=='__main__':main()
