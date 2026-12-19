"""Exact charged box-partition bounds. Standard library only, no solver."""
from fractions import Fraction
from itertools import product
from math import prod,ceil
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
path=Path(sys.argv[1]) if len(sys.argv)>1 else here/'small_prices.tsv'
fee={tuple(v[:3]):v[3] for l in path.read_text().splitlines() if (v:=list(map(int,l.split())))}
def cost(point):return fee[tuple(sorted(point))]
def cert(t):
 V=prod(t); proper=[(q,prod(q),cost(q)) for q in product(*(range(1,d+1) for d in t)) if q!=t];
 split,i,u=min((cost(t[:i]+(u,)+t[i+1:])+cost(t[:i]+(t[i]-u,)+t[i+1:]),i,u) for i in range(3) for u in range(1,1+t[i]//2))
 rows=[];minlower=split+1
 for q,v,r in proper:
  # The least expensive box per unit volume costs at most split/V in any contender.
  if r*V>v*split:continue
  # Every box other than the anchor must be disjoint on a physical coordinate axis.
  # The least-cost box per volume is the anchor; this eliminates strictly cheaper coins.
  menus={}
  for p,w,k in proper:
   if k*v<r*w or all(x+y>z for x,y,z in zip(q,p,t)):continue
   menus[w]=min(k,menus.get(w,k))
  L=V-v; dens=min(Fraction(k,w) for w,k in menus.items());simple=r+ceil(L*dens)
  if simple>split:
   val=simple;method='density'
  else:
   dp=[0]+[10**9]*L
   for w,k in menus.items():
    for j in range(w,L+1):dp[j]=min(dp[j],dp[j-w]+k)
   val=r+dp[-1];method='integer volume'
  minlower=min(minlower,val);rows.append([q,val,method]);
 return dict(target=t,fee=cost(t),proper_shapes=len(proper),eligible_anchors=len(rows),slab_upper=split,slab_axis=i,slab_cut=u,lower=minlower,anchors_at_bound=[q for q,w,_ in rows if w==minlower], integer_volume_rows=[z for z in rows if z[-1]=='integer volume'])
if __name__=='__main__':
 targets=[(7,7,9),(7,7,4),(7,7,5),(9,9,9),(7,7,7),(4,4,4),(5,5,5),(2,4,5)];results=[cert(s) for s in targets];print(json.dumps(results,indent=2))
