"""Finite two/three-sequential projection certificates for pinned exterior releases."""
from itertools import product, permutations,combinations
from pathlib import Path
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent/'f429-replay/verify_F429_D961_integer17_and_M4_integer49.json').read_text())
Q=json.loads((p.parent/'f428-replay/verify_F428_D961_rank17.json').read_text())
def rank(A):
 D={}
 for v in A:
  while v:
   k=v.bit_length()-1
   if k in D:v^=D[k]
   else:D[k]=v;break
 return len(D)
b0=[]
for a in range(3):
 H={}
 for q in (v[a]for v in Q['ambient_binary_slot_factors']):
  while q:
   j=q.bit_length()-1
   if j in H:q^=H[j]
   else:H[j]=q;break
 assert len(H)==8
 b0.append(H)
def quotient(q,a):
 for j,u in sorted(b0[a].items(),reverse=True):
  if q>>j&1:q^=u
 return q
def dyad(a,b):
 return sum(b<<(16*i)for i in range(16)if a>>i&1)
def mask(s):
 return sum((v%2)<<i for i,v in enumerate(s))
S=[tuple(mask(v)for v in t)for t in D['slots'][:32]]
T=[tuple(quotient(v,a)for a,v in enumerate(t))for t in S]
def flat_rank(E,AO,b,c):
 P=[dyad(x,y)for x,y in zip(E[b],E[c])]
 rr=[]
 for i in range(16):
  z=0
  for x,w in zip(AO,P):
   if x>>i&1:z^=w
  rr.append(z)
 return rank(rr)
def test(J):
 k=len(J);E=[tuple(S[j][a]for j in J)for a in range(3)]
 O=[tuple(T[j][a]for j in J)for a in range(3)]
 r=[rank(x)for x in O];d=[rank(x)for x in E]
 q=[flat_rank(E,O[a],(a+1)%3,(a+2)%3)for a in range(3)]
 best=0
 for a,b,c in permutations(range(3)):
  if d[c]!=r[c]:continue
  if q[a]==k:return k
  if d[a]==r[a]:best=max(best,q[a]);continue
  s=0
  if d[c]==k:
   s=k
   for x in range(1<<k):
    I=[i for i in range(k)if x>>i&1];U=[i for i in range(k)if not(x>>i&1)]
    if rank(E[a][i]for i in U)>rank(O[a][i]for i in U):continue
    s=min(s,rank(O[b][i]for i in I))
  elif rank(dyad(v,w)for v,w in zip(O[b],E[c]))==k:
   s=1
  best=max(best,q[a]+s)
 return best
counts={}
UNRESOLVED=[]
for k in range(1,5):
 H=Counter()
 for J in combinations(range(32),k):
  r=test(J)
  H[r]+=1
  if k==4 and r<k:UNRESOLVED.append(J)
 counts[k]=H
 print(k,H,flush=True)
(p/'scout_F430_sequential_exterior_charges.json').write_text(json.dumps(dict(hist=counts,unresolved_k4=UNRESOLVED),indent=2)+'\n')
