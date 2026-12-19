"""Maximum possible reshuffled rank at each given budget, bracketed by a slicing construction and a general oblique span relaxation."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from math import prod
import json,sys
from functools import lru_cache
here=Path(__file__).parent
T={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in (here/'small_prices.tsv').read_text().splitlines()}
fee=lambda p: T[tuple(sorted(p))]
def fees(t,H):
 @lru_cache(None)
 def fill(q):
  N=prod(q);out=[fee(q) if h<N else 0 for h in range(H+1)]
  if q==tuple(sorted(t)):out=[10**9 if h<N else 0 for h in range(H+1)]
  for i,s in enumerate(q):
   if i and s==q[i-1]:continue
   for u in range(1,1+s//2):
    p=tuple(sorted(q[:i]+(u,)+q[i+1:]));r=tuple(sorted(q[:i]+(s-u,)+q[i+1:])); A=fill(p);B=fill(r)
    for h in range(H+1):out[h]=min(out[h],min(A[j]+B[h-j] for j in range(h+1)))
  return out
 return fill(tuple(sorted(t)))
def run(t,lo,hi):
 N=prod(t);H=40;prices=fees(t,H);L={b:N-next(h for h,k in enumerate(prices) if k<=b) for b in range(lo,hi+1)};obs={b:(v,None) for b,v in L.items()};P=[(p,prod(p),fee(p)) for p in product(*(range(1,d+1) for d in t)) if p!=t]
 for q,v,r in P:
  if r>hi or r*min(L.values())>v*hi:continue
  M={}
  for p,w,k in P:
   if k*v<r*w or k>hi-r:continue
   g=w-prod(max(0,a+b-c) for a,b,c in zip(p,q,t));M[k]=max(g,M.get(k,0))
  D=[0]*(hi-r+1)
  for h in range(1,len(D)):D[h]=max([D[h-1]]+[gain+D[h-k] for k,gain in M.items() if k<=h])
  for b in range(max(lo,r),hi+1):
   upper=min(N,v+D[b-r],v*b//r)
   if upper>obs[b][0]:obs[b]=(upper,q)
 return [(b,L[b],*obs[b]) for b in sorted(L)]
if __name__=='__main__':print(json.dumps(run((7,7,9),300,320),indent=2))
