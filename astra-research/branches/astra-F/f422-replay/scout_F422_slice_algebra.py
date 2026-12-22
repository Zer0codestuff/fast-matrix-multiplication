import json,itertools
from pathlib import Path
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
def rank(A):
 P={}
 for a in A:
  while a:
   k=a.bit_length()-1
   if k in P:a^=P[k]
   else:P[k]=a;break
 return len(P)
def xor_m(x,y):return tuple(a^b for a,b in zip(x,y))
def inv(A):
 a=[v|(1<<(8+i)) for i,v in enumerate(A)]
 for j in range(8):
  i=next((k for k in range(j,8)if a[k]>>j&1),None)
  if i is None:return
  a[i],a[j]=a[j],a[i]
  for k in range(8):
   if k!=j and a[k]>>j&1:a[k]^=a[j]
 return tuple(v>>8 for v in a)
def mult(A,B):
 s=[0]*256
 for x in range(1,256):z=x&-x;s[x]=s[x^z]^B[z.bit_length()-1]
 return tuple(s[x]for x in A)
def flat(A):return sum(u<<(8*i) for i,u in enumerate(A))
for mode in range(3):
 U=[[[0]*8 for _ in range(8)]for _ in range(3)] if False else [[0]*8 for _ in range(8)]
 for i,j,k in itertools.product(range(8),repeat=3):
  v=(i,j,k);U[v[mode]][v[(mode+1)%3]]|=((T[i][j]>>k)&1)<<v[(mode+2)%3]
 S=[(0,)*8]*256
 for x in range(1,256):
  z=x&-x;S[x]=xor_m(S[x^z],U[z.bit_length()-1])
 hist={}
 for x in range(1,256):
  i=inv(S[x])
  if i is None:continue
  C=[mult(u,i)for u in U];V=[flat(c)for c in C]
  R=rank(V+[flat(mult(a,b))for a,b in itertools.product(C,repeat=2)])
  hist[R]=hist.get(R,0)+1
 print(mode,hist)
