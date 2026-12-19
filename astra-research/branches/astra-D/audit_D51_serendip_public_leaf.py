"""Reconstruct pinned public integer serendipitous leaves from equal factor groups."""
from pathlib import Path
from itertools import permutations,product,combinations
from collections import defaultdict,Counter
import json,sys
from audit_D51_materialize_integral import dense,pbase,here
from audit_D43_materialize_dyadic_6d_witness import orient
BASES={
 (9,12,24):('3x4x8_m75_10fb0c6d58e2af40ff645901c9ec61969f8bbcd5_Z.json',1515),
 (9,13,24):('3x4x13_m123_1fbde9a51611464b4cbd42233d35e8a17f94961f_ZT.json',1662),
 (9,15,24):('3x4x5_m47_91d7e0b99934e718847a4e05362ffee3701dd52c_ZT.json',1873),}
N=48
prices=dict(zip(((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),map(int,(here/'audit_D51_integer-closure-two-level-cap48.txt').read_text().split()),strict=True))
def scout(K):
 f,goal=BASES[K];A,T=dense(pbase/'serendipitous_base'/f);o=[]
 for U in sorted(set(permutations(A))):
  if any(k%u for k,u in zip(K,U)):continue
  q=tuple(k//u for k,u in zip(K,U));_,R=orient((A,T),U);w0=prices[tuple(sorted(q))];I=[]
  for j in range(3):
   G=defaultdict(list)
   for b,(w,V)in enumerate(R):G[V[j]].append(b)
   a=(j+2)%3
   for group in G.values():
    if len(group)<=1:continue
    for n in range(2,len(group)+1):
     h=list(q);h[a]*=n;h=tuple(h);r=prices.get(tuple(sorted(h)),10**9);s=n*w0-r
     if s<=0:continue
     for Z in combinations(group,n):I.append((s,j,Z,h,r))
  # Conflict graph components; exact memoized weighted set packing by pivot. Isolated groups common.
  P=[sum(1<<j for j in z[2])for z in I];adj=[{k for k,m in enumerate(P)if m&p}for p in P];seen=set();C=[]
  for ii in range(len(P)):
   if ii in seen:continue
   s={ii};d=[ii]
   for k in d:
    for m in adj[k]-s:d.append(m);s.add(m)
   C.append(sorted(s));seen|=s
  from functools import lru_cache as memo
  S=[]
  for J in C:
   p=0
   for j in J:p|=P[j]
   @memo(None)
   def best(p):
    if not p:return (0,())
    i=p&-p;O=best(p^i)
    for j in J:
     m=P[j]
     if m&i and m&p==m:
      q,V=best(p^m);O=max(O,(q+I[j][0],V+(j,)))
    return O
   S.extend(best(p)[1])
  out=dict(shape=K,outer=U,outer_file=f,inner=q,inner_rank=w0,initial=len(R)*w0,choices=len(I),components=[len(x)for x in C],rank=len(R)*w0-sum(I[i][0]for i in S),groups=[I[i]for i in S],target=goal)
  o.append(out)
 return sorted(o,key=lambda z:z['rank'])
if __name__=='__main__':
 P=[scout(k)for k in BASES];(here/'audit_D51_serendip_public_leaf_plan.json').write_text(json.dumps(P,indent=2)+'\n')
 for L in P:
  for W in L:
   print({k:v if k!='groups'else sorted(Counter((a,tuple(h),r)for s,a,S,h,r in v).items())for k,v in W.items()},flush=True)
