from pathlib import Path
from itertools import product
from collections import Counter
import json,re,subprocess
p=Path(__file__).parent
repo=p.parent
D=json.loads((repo/'f429-replay/verify_F429_D961_integer17_and_M4_integer49.json').read_text())
S=[tuple(sum((v%2)<<i for i,v in enumerate(leg))for leg in t)for t in D['slots']]
G=json.loads((repo.parent/'astra-D'/'scout-D963-DPS48-binary-exterior-symmetry.json').read_text())
P0=[tuple(d['outer_permutation'])for d in G]
for q in P0:assert sorted(q)==list(range(32))
J=json.loads((p/'verify_F431_transverse_four_release.json').read_text())['unresolved']['5']
C={tuple(o)for o in J}
R=[]
while C:
 a=min(C);C.remove(a)
 H={tuple(sorted(q[i]for i in a))for q in P0}
 R.append((a,len(C&H)+1));C-=H
print('orbit representatives (scout only)',len(R),Counter(n for a,n in R),R,flush=True)
B=p/'binary-release5'
B.mkdir(exist_ok=True)
def coord(Q):
 E={};V=[]
 for u in Q:
  while u:
   k=u.bit_length()-1
   if k in E:u^=E[k][0]
   else:E[k]=(u,len(V));V.append(u);break
 X=[]
 for q in Q:
  u=q;z=0
  while u:
   k=u.bit_length()-1
   v,i=E[k];u^=v;z^=1<<i
  assert q==xor(v for i,v in enumerate(V)if z>>i&1)
  X.append(z)
 return (V,X)
def xor(L):
 z=0
 for u in L:z^=u
 return z
def evaluate(X):
 D=set()
 for t in X:
  a=[tuple(k for k in range(16)if v>>k&1)for v in t]
  for x in product(*a):
   if x in D:D.remove(x)
   else:D.add(x)
 return D
hits=[]
for h,(a,n) in enumerate(R):
 I=[S[i]for i in a]+S[32:]
 M=[coord([t[b]for t in I])for b in range(3)]
 T=list(map(tuple,zip(*[L for C,L in M])))
 src='22\n'+''.join(' '.join(map(str,t))+'\n'for t in T)
 (B/f'packet{h}.in').write_text(src)
 res=subprocess.run([repo/'rank48-public'/'residual_binary_flip_walk_wide.run','6000000','4','16000',str(4311+h)],input=src, text=True,capture_output=True,check=True)
 (B/f'packet{h}.log').write_text(res.stdout)
 out=res.stdout.strip().splitlines()[-1]
 r=int(out.split()[3])
 print(h,a,n,[len(C)for C,L in M],r,flush=True)
 if r<22:
  bag=[tuple(map(int,t.split(',')))for t in out.split(' terms ',1)[1].split()]
  U=[tuple(xor(v for k,v in enumerate(M[b][0])if t[b]>>k&1)for b in range(3))for t in bag]
  assert evaluate(U)==evaluate(I)
  hits.append(dict(removed=a,rank=r,ambient=U,dims=[len(C)for C,L in M],packet=h))
  (B/'hits.json').write_text(json.dumps(hits,indent=2)+'\n')
print('hits',len(hits),flush=True)
