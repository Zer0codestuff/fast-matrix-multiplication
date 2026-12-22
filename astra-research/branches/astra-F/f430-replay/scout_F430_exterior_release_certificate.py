"""One-sided split-charge certificate for releasing pinned exterior atoms."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent/'f429-replay/verify_F429_D961_integer17_and_M4_integer49.json').read_text())
Q=json.loads((p.parent/'f428-replay/verify_F428_D961_rank17.json').read_text())
P0=[set(v[a]for v in Q['ambient_binary_slot_factors'])for a in range(3)]
def rank(A):
 D={}
 for v in A:
  while v:
   k=v.bit_length()-1
   if k in D:v^=D[k]
   else:D[k]=v;break
 return len(D)
assert all(rank(L)==8 for L in P0)
def mask(s):
 return sum((v%2)<<i for i,v in enumerate(s))
S=[tuple(mask(v)for v in t)for t in D['slots'][:32]]
basis=[]
for a in range(3):
 H={}
 for q in P0[a]:
  while q:
   j=q.bit_length()-1
   if j in H:q^=H[j]
   else:H[j]=q;break
 basis.append(H)
def quotient(q,a):
 for j,u in sorted(basis[a].items(),reverse=True):
  if q>>j&1:q^=u
 return q
T=[tuple(quotient(v,a)for a,v in enumerate(t))for t in S]
print('number of exterior vectors outside ordinary core support',Counter(sum(bool(v)for v in t)for t in T))
print('axiswise',(sum(bool(t[0])for t in T),sum(bool(t[1])for t in T),sum(bool(t[2])for t in T)))
def decouple(J):
 E={a:[S[j][a]for j in J]for a in range(3)}
 O={a:[T[j][a]for j in J]for a in range(3)}
 r=[rank(O[a])for a in range(3)];d=[rank(E[a])for a in range(3)]
 for a,b in product(range(3),repeat=2):
  if a==b:continue
  if r[a]==len(J) and d[b]==r[b]:
   return True
 return False
H={}
for k in range(1,6):
 h0=[]
 for I in combinations(range(32),k):
  if not decouple(I):h0.append(I)
 H[k]=(len(h0),h0[:128])
 print(k,'unresolved ordinary additivity by two-mode kernel certificate',len(h0),h0[:10],flush=True)
(p/'scout_F430_exterior_release_certificate.json').write_text(json.dumps(dict(binary_quotient_dirs=T,counts=H),indent=2)+'\n')
