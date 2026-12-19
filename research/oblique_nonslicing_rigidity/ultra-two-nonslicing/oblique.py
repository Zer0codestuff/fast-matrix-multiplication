"""Oblique product-subspace span certificate. Check both residual dimensions and budget.

This works without any coordinate assumptions on the physical-index maps.
The two implementations have opposite DP variables and different anchor filters.
"""
from pathlib import Path
from itertools import product
from math import prod
import json
here=Path(__file__).parent
T={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in (here/'small_prices.tsv').read_text().splitlines()}
fee=lambda p: T[tuple(sorted(p))]
def compete(target,upper):
 V=prod(target); pset=[s for s in product(*(range(1,d+1) for d in target)) if s!=target]; rows=[]
 for q in pset:
  W=prod(q);r=fee(q)
  if r*V>upper*W:continue
  # Relative to the marked (least price/dimension) image, another image's quotient rank
  # is at most volume minus product of the three forced factor-intersection dimensions.
  M={}
  for p in pset:
   w=prod(p);k=fee(p)
   if k*W<r*w:continue
   d=w-prod(max(0,a+b-c) for a,b,c in zip(p,q,target));
   if d:M[d]=min(M.get(d,k),k)
  rem=V-W;dp=[0]*(rem+1)
  for j in range(1,rem+1):dp[j]=min(v+dp[max(0,j-k)] for k,v in M.items())
  rows.append((r+dp[rem],q))
 return min(upper+1,min(z[0] for z in rows)),[q for z,q in rows if z<=upper]

def budget(target,B):
 # Independent recurrence: maximum quotient dimension at each total budget. Enumerate *all*
 # candidate marked boxes; allow any other box regardless of efficiency (we can safely retain
 # the lower bound on price-per-volume when designating a minimum-density anchor).
 from fractions import Fraction
 C=[];V=prod(target)
 for p in product(*(range(1,d+1) for d in target)):
  if p!=target:C.append((p,prod(p),fee(p)))
 out=[]
 for q,v,r in C:
  den=Fraction(r,v)
  if den>Fraction(B,V):continue
  P={}
  for p,w,k in C:
   if Fraction(k,w)<den or k>B-r:continue
   meet=1
   for i in range(3):meet*=max(0,q[i]-(target[i]-p[i]))
   P[k]=max(P.get(k,0),w-meet)
  n=B-r;ds=[0]*(n+1)
  for u in range(1,n+1):ds[u]=max([ds[u-1]]+[gain+ds[u-cost] for cost,gain in P.items() if cost<=u])
  if v+ds[-1]>=V:out.append(q)
 return out

def main():
 S=[(7,7,9),(7,7,4),(7,7,5),(9,9,9),(7,7,7),(4,4,4),(5,5,5),(2,4,5)];results=[]
 for t in S:
  ub,i,u=min((fee(t[:i]+(u,)+t[i+1:])+fee(t[:i]+(t[i]-u,)+t[i+1:]),i,u) for i in range(3) for u in range(1,1+t[i]//2))
  lb,anchors=compete(t,ub);assert not budget(t,lb-1);assert set(anchors)==set(budget(t,ub));results.append(dict(target=t,whole_price=fee(t),lower=lb,upper=ub,split=[i,u],anchors_at_upper_budget=anchors));
 print(json.dumps(results,indent=2))
if __name__=='__main__':main()
