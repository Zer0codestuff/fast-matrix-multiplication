"""Koszul rank tests on finite-field hyperplanes / optional two-term cuts."""
import json
from pathlib import Path
from collections import Counter
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
def xor(M):
 a=0
 for u in M:a^=u
 return a
def rref(A):
 P={}
 for a in A:
  while a:
   k=(a&-a).bit_length()-1
   if k in P:a^=P[k]
   else:P[k]=a;break
 return list(P.values())  # echelon spanning basis suffices
def rank(A):
 P={}
 for a in A:
  while a:
   k=a.bit_length()-1
   if k in P:a^=P[k]
   else:P[k]=a;break
 return len(P)
def koszul(B,T0,q):
 d=len(B)
 L={u:j for j,u in enumerate(u for u in range(1<<d)if u.bit_count()==q)}
 H=[u for u in range(1<<d)if u.bit_count()==q+1]
 M=[T0[a]for a in B]
 W=[]
 for u in H:
  for i in range(8):
   w=0
   for a in range(d):
    if u>>a&1:w|=M[a][i]<<(8*L[u^(1<<a)])
   W.append(w)
 return rank(W)
def check():
 E=[]
 for a in range(3):
  S=[[0]*8 for _ in range(8)]
  for i in range(8):
   for j in range(8):
    for k in range(8):
     x=(i,j,k);S[x[a]][x[(a+1)%3]]|=((T[i][j]>>k)&1)<<x[(a+2)%3]
  T0=[[xor(S[i][j] for i in range(8)if x>>i&1)for j in range(8)]for x in range(256)]
  hist=Counter()
  R={}
  for n in range(1,256):
   B=rref([x for x in range(1,256)if not (n&x).bit_count()%2])
   assert len(B)==7
   q=koszul(B,T0,3)
   hist[q]+=1;R[n]=q
  print(a,hist,flush=True)
  E.append(dict(mode=a,hist=hist,koszul_rank_per_nonzero_normal=R))
 (p/'verify_F426_binary_split_hyperplane_ranks.json').write_text(json.dumps(E,indent=2)+'\n')
if __name__=='__main__':check()
