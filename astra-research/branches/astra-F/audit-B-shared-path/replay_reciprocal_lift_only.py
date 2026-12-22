#!/usr/bin/env python3
"""Treat B's published quotient tiles as input; independently verify the physical lift and bank ledger."""
from pathlib import Path
from collections import Counter
import json
from itertools import product
P=Path(__file__).resolve().parent
B=P.parent.parent/'astra-B'/'sparse-cycle-amplification'/'RECIPROCAL-ORBIT-EXACT-REPLAY.json'
D=json.loads(B.read_text())
TILES=D['coset_tiles']
def field(h):
 q=3**h
 F={1:[0],2:[1,0],3:[-1,-1,0],4:[2,1,0,0],5:[1,-1,0,0,0]}[h]
 def digits(w):return tuple(w//3**j%3 for j in range(h))
 def enc(L):return sum(3**j*(x%3) for j,x in enumerate(L))
 X=list(map(digits,range(q)))
 A=[[enc([x+y for x,y in zip(u,v)]) for v in X] for u in X]
 M=[]
 for u in X:
  R=[]
  for v in X:
   L=[0]*(2*h-1)
   for i,x in enumerate(u):
    for j,y in enumerate(v):L[i+j]+=x*y
   for i in range(2*h-2,h-1,-1):
    for j,x in enumerate(F):L[i-h+j]-=x*L[i]
   R.append(enc(L[:h]))
  M.append(R)
 for i in range(1,q):assert sorted(M[i])==list(range(q))
 N=[L.index(0) for L in A];I=[0]+[L.index(1) for L in M[1:]]
 return q,A,M,N,I
def run(h,fixture):
 q,A,M,N,I=field(h)
 def ap(g,u,v):
  a,b,c,d=g
  return A[M[a][u]][M[b][v]],A[M[c][u]][M[d][v]]
 # Expand the given tiles without examining their group/coset derivation.
 seen=set();ledger=[];nb=0
 for u,v in product(range(1,q),repeat=2):
  if v in (u,N[u]) or (u,v) in seen:continue
  nb+=1
  for start,leaf,center in TILES:
   C,A0=ap(start,u,v);Ac,X=ap(leaf,u,v);Cc,Xc=ap(center,u,v)
   assert A0==Ac and C==Cc and X==Xc
   for z in [(C,A0),(A0,X),(C,X)]:
    assert z not in seen;seen.add(z)
   ledger.append((I[A0],I[C],I[X]))
 assert nb==fixture['orbits'] and len(ledger)==fixture['quotient_paths']
 S=Counter();K=set();out=bytearray(q**3) if q<=81 else None
 for a,c,x in ledger:
  assert a and c and c!=a and x and x!=a and M[A[c][N[a]]][x]==M[a][c]
  S[a]+=1
  if out is None:continue
  ax,cx,ac=M[a][x],M[c][x],M[a][c]
  for b in range(q):
   e=A[b][N[ac]]
   assert A[cx][e]==A[ax][b] and A[M[c][a]][e]==b
   assert A[e][ac]==b and A[M[a][a]][b]!=b
   K.add((a,b))  # two independently indexed data vertices carry the same labels
   for k in ((a*q+b)*q+x,(c*q+e)*q+x,(c*q+e)*q+a):
    assert not out[k];out[k]=1
 assert all(S[a]==(q-3)//3 for a in range(1,q))
 if out is not None:
  assert len(K)==fixture['shared_banks']
  for a,b,x in product(range(q),repeat=3):
   assert bool(out[(a*q+b)*q+x])==bool(a and x and x not in (a,N[a]))
 banks=len(S)*q;np=len(ledger)*q;fallback=q**3-3*np
 R=5*np+2*banks+2*fallback
 assert (banks,np,fallback,R)==(fixture['shared_banks'],fixture['lifted_paths'],fixture['fallback_outputs'],fixture['algorithm_count'])
 return {'q':q,'opaque_quotient_paths':len(ledger),'physical_outputs_checked':q**3 if out is not None else 0,
         'bank_count':banks,'paths_per_active_bank':(q-3)//3,'price':R,'fallback':fallback}
logs=[run(h,v) for h,v in zip(range(1,6),D['fixtures'])]
(P/'reciprocal_lift_only_result.json').write_text(json.dumps(logs,indent=2)+'\n')
print(logs)
