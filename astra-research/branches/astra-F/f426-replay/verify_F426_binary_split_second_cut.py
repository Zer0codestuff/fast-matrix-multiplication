from pathlib import Path
from itertools import product
from collections import Counter
import json
from census_F426_binary_split_substitution import rref,rank,xor
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
C=json.loads((p/'verify_F426_binary_split_hyperplane_ranks.json').read_text())
def sl(A):
 return [[xor(A[i][r]for i in range(len(A))if u>>i&1)for r in range(len(A[0]))]for u in range(1<<len(A))]
def elts(L):return [z for z in range(8)if L>>z&1]
H={}
for x in range(1,256):H[x]=rref([v for v in range(1,256)if not (v&x).bit_count()%2])
def kos_rows(S,A,B,C,q=3):
 d=len(A);L={u:j for j,u in enumerate(u for u in range(1<<d)if u.bit_count()==q)}
 M=[[sum((xor(S[a][i]for i in elts(b))&c).bit_count()%2<<k for k,c in enumerate(C))for b in B]for a in A]
 W=[]; n=len(C)
 for u in range(1<<d):
  if u.bit_count()!=q+1:continue
  for i in range(len(B)):
   w=0
   for a in range(d):
    if u>>a&1:w|=M[a][i]<<(n*L[u^(1<<a)])
   W.append(w)
 return W

def kproj(K,domain,n):
 out=[]
 for row in K:
  q=0
  for j in range(35):
   s=(row>>(j*n))&((1<<n)-1)
   q|=sum(((s&v).bit_count()%2)<<k for k,v in enumerate(domain))<<(j*len(domain))
  out.append(q)
 return out

def kt(A,n):
 B=[0]*n
 for i,r in enumerate(A):
  while r:
   z=r&-r;r^=z;B[z.bit_length()-1]|=1<<i
 return B

E=[1<<x for x in range(8)]
M=sl(T)
out=[]
for u,r in C[0]['koszul_rank_per_nonzero_normal'].items():
 u=int(u)
 if r>260:continue
 KU=kos_rows(M,H[u],E,E)
 assert rank(KU)==r
 UT=kt(KU,280)
 R=[[],[]]
 for z in range(1,256):
  if rank(kproj(KU,H[z],8))<=240:R[0].append(z)
  if rank(kproj(UT,H[z],8))<=240:R[1].append(z)
 out.append([u,r,R])
 print(u,r,len(R[0]),len(R[1]),flush=True)
(p/'verify_F426_binary_split_second_cut.json').write_text(json.dumps(out,indent=2)+'\n')
print('killed',sum(not b or not c for u,r,(b,c)in out),'/',len(out))
