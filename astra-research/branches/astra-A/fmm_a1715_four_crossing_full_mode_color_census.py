"""Enumerate exclusive-color supports with four crossing slots and an independent C mode."""
from pathlib import Path
import itertools as it,json,collections as co
K=range(3);O=range(4)
slots=[(a,b,c)for a,b,c in it.product(range(4),repeat=3)
 if not((a&1 and b&2)or(b&1 and a&2)) and (bool((a|b)&1 and c&2)or bool((a|b)&2 and c&1))]
def swap(i):return ((i&1)<<1)|((i&2)>>1)
def canon(V):
 return min(tuple(sorted((f(z[a]),f(z[1-a]),f(z[2]))for z in V))for f in (lambda x:x,swap)for a in (0,1))
def main():
 D={};C=co.Counter();
 for L in it.product(slots,repeat=4):
    V=tuple(zip(*L));S={}
    for h,g in it.permutations(K,2):
       S[h,g]=[i for i in O if V[h][i]&1 and V[g][i]&2]
    assert not(S[0,1]or S[1,0])
    if any(len(W)==1 for W in S.values()):continue
    if any(len(W)==2 and len({V[3-h-g][i]for i in W})!=1 for (h,g),W in S.items()):continue
    # Coincident full third rays also force coincidences transitively.
    H=[{i:{i}for i in O}for _ in K]
    for (h,g),W in S.items():
       if len(W)==2:
          z,t=W;A=H[3-h-g];I=A[z]|A[t]
          for i in I:A[i]=I
    if any(len({V[h][j]for j in I})>1 for h,A in enumerate(H)for I in A.values()):continue
    G={i:{i}for i in O}
    for W in S.values():
       if W:
         J=set().union(*(G[i]for i in W))
         for i in J:G[i]=J
    cc=tuple(sorted({tuple(sorted(J))for J in G.values()}))
    k=tuple(sorted(map(len,cc)));C[str(k)]+=1
    Z=canon(L);D.setdefault(Z,dict(profile=Z,component=k,example=L))
 print('slots',len(slots),'ordered',sum(C.values()),'orbits',len(D),'components',dict(C))
 for k in sorted(C):print(k,sum(1 for g in D.values()if str(g['component'])==k))
 with Path('FMM-A1715-four-crossing-full-mode-color-census-result.json').open('x')as file:json.dump(dict(tally=C,orbits=[D[k]for k in sorted(D)]),file,indent=2)
if __name__=='__main__':main()
