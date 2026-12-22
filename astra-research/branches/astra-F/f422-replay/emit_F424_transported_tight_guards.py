"""Pin exact target, transport the six capacity guards, derive heavy orbit roots."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from collections import Counter
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def readpin(name,pin):
 raw=(P/name).read_bytes()
 assert sha256(raw).hexdigest()==pin
 return json.loads(raw)
D=readpin('scout-D964-DPS48-binary-orbit-search-input.json','14778eb5a15ec74aa7c8e48eb5df4e4184cbd0830faf7d2c78a00c74db0421e3')
G=readpin('verify-D966-DPS48-binary-tight-saturated-palette.json','ecffee899275d54b63554c2e44a155da54356615afaaac80da1e52e28433c54c')
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
S={(i,j,k) for i in range(8)for j in range(8)for k in range(8)if T[i][j]>>k&1}
assert S==set(map(tuple,D['binary_target']))
GU=[(s['dual_functionals'],s['rhs'])for s in G['six_dual_constraints']]
assert len(GU)==6 and sum(c for a,c in GU)==64
for a,c in GU:
 assert (len(a)==1 and c==8) or (len(a)==3 and a[0]^a[1]==a[2] and c==12 and len(set(a))==3)
 assert all(0<u<256 for u in a)

def dot(x,y):return (x&y).bit_count()%2
def wt(x):return sum(any(dot(y,x)for y in u)for u,c in GU)
def r(A):
 R={}
 for v in A:
  while v:
   k=v.bit_length()-1
   if k in R:v^=R[k]
   else:R[k]=v;break
 return len(R)
def sl(a,x):
 U=[0]*8
 for u in S:
  if x>>u[a]&1:U[u[(a+1)%3]]^=1<<u[(a+2)%3]
 return U

for X,c in GU:
 assert all(r(sl(0,x))==8 for x in X)
W={x:wt(x)for x in range(1,256)}
H={x for x in W if W[x]>4}
assert Counter(W.values())=={0:15,4:208,6:32}
acts=[]; rootguard=[set()for _ in range(3)]; A=[set(range(1,256))for _ in range(3)]
heavy=[set()for _ in range(3)]
for perm,X in D['actions']:
 assert sorted(perm)==[0,1,2]
 assert all(sorted(M)==list(range(256)) and not M[0] and all(M[x]==M[x^(x&-x)]^M[x&-x] for x in range(1,256)) for M in X)
 Q=set()
 pinv=[perm.index(j) for j in range(3)]
 for u in S:
  L=[[k for k in range(8)if X[a][1<<u[a]]>>k&1]for a in range(3)]
  for x in product(*L):Q.symmetric_difference_update([tuple(x[j]for j in pinv)])
 assert Q==S
 a=perm[0]; g=X[0]
 if a==0:acts.append(g)
 heavy[a].update(g[x]for x in H)
 A[a]&={g[x]for x in W if W[x]==4}
 inv=X[0][:]
 for x,y in enumerate(g):inv[y]=x
 for U,c in GU:
  for u in U:
   v=sum(dot(u,inv[1<<i])<<i for i in range(8))
   rootguard[a].add(v)
assert list(map(len,A))==[208]*3 and list(map(len,heavy))==[32]*3 and list(map(len,rootguard))==[12]*3
assert len(acts)==384
for a in range(3):assert all(r(sl(a,x))==8 for x in rootguard[a])
R=[min(q[x]for q in acts)for x in range(256)]
assert all(R[q[x]]==R[x]for q in acts for x in range(256))
print('verified all',len(D['actions']),'binary tensor actions; heavy roots',Counter(R[x]for x in H))
assert Counter(R[x]for x in H)=={17:24,22:8}
for v0 in [17,22]:
 a2=[q for q in acts if q[v0]==v0]
 R2=[min(q[x]for q in a2)for x in range(256)]
 assert all(R2[q[x]]==R2[x]for q in a2 for x in range(256))
 (p/f'orbits_0_after_{v0}.txt').write_text(' '.join(map(str,R2))+'\n')
 print('root',v0,'size',len(a2),'nonzero-other orbits',len(set(R2)-{0,v0}))
f=p/'F424_all_nonheavy_guards.txt'
f.write_text(''.join(f'{len(a)} '+' '.join(map(str,sorted(a)))+'\n'+f'{len(s)} '+' '.join(map(str,sorted(s)))+'\n'for a,s in zip(A,rootguard)))
