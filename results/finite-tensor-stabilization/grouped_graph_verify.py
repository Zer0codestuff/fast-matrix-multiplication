from itertools import product,combinations
from fractions import Fraction as F
import random,json
random.seed(20761224)
N=K=0
for _ in range(5000):
 k=random.choice((3,4,5,6));es=list(combinations(range(k),2));m=random.choice((1,2,3))
 bip=random.randrange(1,(1<<k)-1)
 H=[random.randrange(1,4) if (bip>>u&1)!=(bip>>v&1) and random.randrange(2) else 0 for u,v in es]
 if not any(H):continue
 gs=[tuple(random.randrange(3) for _ in es) for i in range(m)]
 active=0
 for u,v in es:
  j=es.index((u,v))
  if H[j] or any(g[j] for g in gs):active|=1<<u|1<<v
 def cut(s,w):return sum(x for (u,v),x in zip(es,w) if (s>>u&1)!=(s>>v&1))
 compatible=[s for s in range(1<<k) if s&active==s and cut(s,H)==sum(H)]
 assert compatible
 ps={s:tuple(cut(s,g) for g in gs) for s in compatible}
 M=max(sum(2**c for c in ps[s]) for s in compatible)
 sats=[s for s in compatible if sum(2**c for c in ps[s])==M]
 n=crit=0
 for P in sats:
  for Q in sats:
   if P!=Q and P&Q==P and ps[P]==ps[Q]:
    B=Q^P
    assert not any(w and ((B>>u&1) or (B>>v&1)) for (u,v),w in zip(es,H))
    n+=1
  for C in sats:
   if P&C or ps[P]!=ps[C]:continue
   B=active^P^C
   if not B:continue
   assert not any(w and ((B>>u&1) or (B>>v&1)) for (u,v),w in zip(es,H))
   h=[]
   for g in gs:
    def cross(S,T):return sum(w for (u,v),w in zip(es,g) if ((S>>u&1) and (T>>v&1)) or ((S>>v&1) and (T>>u&1)))
    assert cross(P,B)==cross(B,C);h.append(cross(P,B))
   assert any(h)
   crit+=1
 assert n==crit
 N+=1;K+=n
# Exact interval measure union bound and conditional profile convex combo.
L=0
for _ in range(3000):
 k=6;ts=[F(random.randrange(21),20) for _ in range(k)]
 es=random.sample(list(combinations(range(k),2)),random.randrange(1,7))
 pts=sorted(set([F(0),F(1)]+ts))
 intervals=[(b-a,(a+b)/2) for a,b in zip(pts,pts[1:])]
 good=sum(w for w,x in intervals if all((ts[u]<x)!=(ts[v]<x) for u,v in es))
 deficit=sum(1-abs(ts[u]-ts[v]) for u,v in es)
 assert 1-good<=deficit
 if good:
  z=sum(w*sum(t<x for t in ts) for w,x in intervals)
  z1=sum(w*sum(t<x for t in ts) for w,x in intervals if all((ts[u]<x)!=(ts[v]<x) for u,v in es))/good
  assert abs(z-z1)<=k*(1-good)
 L+=1
print(json.dumps(dict(heavy_graph_direct_sums=N,nested_compatible_pairs=K,threshold_measure_controls=L),sort_keys=True,indent=2))
