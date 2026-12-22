#!/usr/bin/env python3
"""Exhaustive binary CP ranks up to three in the central leaf-exposure affine space."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
from leaf_exposure import S,outer,tangent
from prepare_and_replay import bits,reduce_rows
def span(B):
 Z=[0]
 for x in B:Z += [p^x for p in Z]
 assert len(set(Z))==len(Z)
 return Z
def enc(V):return sum((z&1)<<j for j,z in enumerate(V))
def affine(A,W):
 M={}
 for a,b in zip(A,W):
  while a:
   j=a.bit_length()-1
   if j not in M:M[j]=a,b;break
   c,d=M[j];a^=c;b^=d
  else:assert not b
 def extend(x,use):
  for j,(a,b) in sorted(M.items()):
   if (x&a).bit_count()%2 != b*use:x^=1<<j
  return x
 return extend(0,1),[extend(1<<j,0) for j in range(64) if j not in M]
P=enc(outer(S[0]));L=[enc(a) for j in range(1,7) for a in tangent(S,j)]
a,B=affine([P,*L],[1]+[0]*len(L));assert len(B)==6
D=Counter();candidates=0
for x in span(B):
 X=x^a
 assert (X&P).bit_count()%2==1 and not any((X&l).bit_count()%2 for l in L)
 M=[[0]*16 for _ in range(3)]
 for t in bits(X):
  i,j,k=t//16,t//4%4,t%4
  M[0][j*4+k]|=1<<i
  M[1][k*4+i]|=1<<j
  M[2][i*4+j]|=1<<k
 U=[reduce_rows(m) for m in M];r=tuple(map(len,U));D[r]+=1
 if max(r)>3:continue
 G={sum(bc<<(16*j) for j in bits(u)) for u,v,w in product(*(span(B)[1:] for B in U)) for bc in [sum(w<<(4*k) for k in bits(v))]}
 assert X not in G
 for z in G:
  assert (X^z) not in G
  assert not any((X^z^z0) in G for z0 in G)
 candidates+=1
out={'affine_dual_dimension':len(B),'complete_dual_count':1<<len(B),'flatten_rank_profiles':[[list(k),v] for k,v in sorted(D.items())],'tested_cp_le3':candidates,'cp_le3':0,'explicit_cp_le4_rows':[0,9,18,36]}
(Path(__file__).resolve().parent/'central_strassen_dual_rank_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,separators=(',',':')))
