#!/usr/bin/env python3
"""Check all pair records used by the marked gauge joins transform literally."""
from pathlib import Path
from functools import lru_cache
from strassen_nested_quota3_nine_code_utility import bits,xor
from collections import Counter
import json
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]]
J={g:i for i,g in enumerate(G)}
M=[list(map(int,l.split())) for l in open('strassen_nested_inner_output_kernel_m0.in')];assert M[0]==[6] and len(M)==7
def act(x,a):return xor(a[j] for j in bits(x))
Q=[]
for *A,B0,B1,B2,B3 in M[1:]:
 B=(B0,B1,B2,B3)
 assert len(A)==4
 X=[act(a,A) for a in range(16)];Y=[act(a,B) for a in range(16)]
 U=[xor(((u>>(4*j))&15)<<(4*k) for j in range(4) for k in bits(A[j])) for u in range(1<<16)]
 V=[xor(((u>>(4*j))&15)<<(4*k) for j in range(4) for k in bits(B[j])) for u in range(1<<16)]
 pi=tuple(J[frozenset((X[a],Y[b],c) for a,b,c in g)] for g in G)
 assert len(set(pi))==36
 Q.append((U,V,pi))
@lru_cache(None)
def mask(pi,x):return sum(1<<pi[j] for j in bits(x))
stat=Counter()
def check(F):
 if not F:return
 keys=set(F)
 assert len(keys)==len(F)
 stat['profiles']+=1
 for a,b,p,res,g in sorted(keys):
  stat['records']+=1
  card=set()
  for U,V,pi in Q:
   x=(U[a>>16]<<16)|V[a&65535];y=(U[b>>16]<<16)|V[b&65535]
   x,y=sorted((x,y))
   z=(x,y,p,res,tuple(mask(pi,u) for u in g));assert z in keys,(a,b,x,y,p,res)
   card.add((x,y))
   stat['images']+=1
  stat['marked']+=((a,b)==min(card))
for p in Path('census-q3-k9-repair/center_stereo').glob('*.raw'):
 A=[];count=0
 for line in p.open():
  if line.startswith('profile '):
   assert count==len(A)
   check(A);A=[];count=int(line.split()[-1]);continue
  t,*l=line.split();assert t=='pair'
  a,b,c,d,p,res,*g=map(int,l);assert len(g)==7
  a,b=sorted(((a<<16)|b,(c<<16)|d));A.append((a,b,p,res,tuple(g)))
 assert count==len(A)
 check(A)
assert stat['profiles']==190 and stat['records']>0
print(dict(stat))
Path('census-q3-k9-repair/center_stereo/kernel_lifting_verify_m0.json').write_text(json.dumps(stat)+'\n')
