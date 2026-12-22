"""A2038. Exact simultaneous reallocation across the hidden-dyad dictionary."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
import json
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def main():
 A=load();p,F=A[4]
 H=json.load(open('FMM-A2037-KW-paired-bank-hidden-dyads-result.json'))
 O=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  P={(t[a],t[b]):t.copy()for t in F};D=[dyad(t[a],t[b])for t in F];J=defaultdict(list)
  for z in H:
   if z['mode']!=h:continue
   for x,y,c in z['examples']:
    if z['side']:x,y=y,x
    o=0
    for i in inds(c):o^=D[i]
    assert o==dyad(x,y)
    if (x,y)in P:continue
    V=[0]*3;V[a]=x;V[b]=y;P[x,y]=V;J[c.bit_count()].append(c)
  # An exact graph-flow control for hidden dyads supported on two
  # old dyads: a gain is equivalent to a connected zero-sum subset.
  G=defaultdict(set)
  for k in J[2]:
   x,y=inds(k);G[x].add(y);G[y].add(x)
  seen=set();sizes=[];good=[]
  for i in G:
   if i in seen:continue
   J0={i};B=[i]
   for j in B:
    w=G[j]-J0;J0.update(w);B.extend(w)
   seen.update(J0);n=len(J0);sizes.append(n)
   assert n<=18
   for k in range(2,n+1):
    for K in combinations(sorted(J0),k):
     V=set(K);X={K[0]};r=[K[0]]
     for j in r:
      w=(G[j]&V)-X;r.extend(w);X.update(w)
     if len(X)<k:continue
     x=0
     for i in K:x^=F[i][h]
     if not x:good.append(K)
  T=list(P.values());K=nullspace([dyad(t[a],t[b])for t in T]);C=components(K,T);W=[]
  for I,K0 in C:
   z=sum(bool(T[i][h])for i in I)
   v=solve(I,K0,T,h,limit=250000)
   if v is None:W.append(dict(before=z,state='not-run',n=len(I),d=len(K0)))
   else:W.append(dict(before=z,after=sum(bool(T[i][h])for i in I),result=v))
  Y=[t for t in T if all(t)];assert tensor(Y,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
  o=dict(mode=h,hidden=len(T)-153,cardinality_hist=sorted((k,len(v))for k,v in J.items()),graph_components=sorted(sizes),connected_zero_sums=good,blocks=W,verified_width=len(Y));print(o,flush=True);O.append(o)
  if len(Y)<153:
   with Path(f'FMM-A2038-KW-hidden-banks-verified-F2-r{len(Y)}.txt').open('x')as file:
    file.write(f'6 6 6 {len(Y)}\n')
    for t in Y:file.write(' '.join(map(str,t))+'\n')
 with Path('FMM-A2038-KW-hidden-dyad-component-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
