from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json,subprocess
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
SS=json.loads((p.parent/'f425-replay/scout_F427_arc_restrictions.json').read_text())
D=[y for t in SS['best'] if t['a']==2 and t['d']==5 for y in t['best'] if y['kr']>72]
def xor(L):
 z=0
 for u in L:z^=u
 return z
def rank(L):
 R={}
 for x in L:
  while x:
   k=x.bit_length()-1
   if k in R:x^=R[k]
   else:R[k]=x;break
 return len(R)
def sl(B):
 S=[[0]*8 for _ in range(8)]
 for i,j,k in product(range(8),repeat=3):
  S[k][i]|=((T[i][j]>>k)&1)<<j
 return [tuple(xor(S[k][j]for k in range(8)if b>>k&1)for j in range(8))for b in B]
def dot(x,y):return (x&y).bit_count()%2
def dims(W):return rank(W)
for i,Q in enumerate(D):
 d=p/f'crop5-{i}';d.mkdir(exist_ok=True)
 A=sl(Q['B'])
 f=d/'tensor.txt';f.write_text(''.join(' '.join(map(str,row))+'\n'for row in A))
 subprocess.run([p/'cap5',f,d],check=True)
 W={}
 for l in (d/'cap_axis0_d3.txt').read_text().splitlines():
  c,*b=map(int,l.split())
  x=frozenset(v for v in range(1,32)if not any(dot(u,v)for u in b))
  assert len(x)==3
  W[x]=c
 assert len(W)==155
 if any(c<0 for c in W.values()):print(i,'lower>13 unconditional from dim3',flush=True);continue
 caps={v:min(min(c for w,c in W.items()if v in w),13-(sum(13-c for w,c in W.items()if v in w)+13)//14)for v in range(1,32)}
 R=Counter(caps.values());print(i,Q['B'],Counter(W.values()),'individual capacity',R,flush=True)
 V=[v for v in caps if caps[v]>0]
 if dims(V)<5:print('lower>13 from span',flush=True);continue
 rs=[rank([xor(A[i][j]for i in range(5)if v>>i&1)for j in range(8)])for v in range(32)]
 req=W.copy()
 for v,c in caps.items():req[frozenset([v])]=c
 for v,r in enumerate(rs):
  if v:req[frozenset(x for x in caps if not dot(x,v))]=13-r
 cnt={v:0 for v in caps}
 slots={v:[u for u in req if v in u]for v in caps}
 nodes=0
 def dfs(V,r):
  global nodes
  nodes+=1
  if not r:
   if dims(v for v in cnt if cnt[v])==5:return cnt.copy()
   return None
  if sum(caps[v]for v in V)<r:return None
  if not V:return None
  a,*V=V
  for x in range(min(r,caps[a],min(req[u]for u in slots[a])), -1,-1):
   for u in slots[a]:req[u]-=x
   cnt[a]=x
   Z=dfs([v for v in V if all(req[u]>0 for u in slots[v])],r-x)
   if Z:return Z
   for u in slots[a]:req[u]+=x
  cnt[a]=0
  return None
 z=dfs(V,13);print('capacity profile',z,'nodes',nodes,flush=True)
 (d/'capacity_result.json').write_text(json.dumps(dict(profile=z,nodes=nodes,source=Q),indent=2)+'\n')
