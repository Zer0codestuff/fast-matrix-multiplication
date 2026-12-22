"""Restrict a mode by a fixed binary subspace, killing terms identically along the Laurent path."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
C=json.loads((p/'scout_F427_core_arc_jets.json').read_text())
def rr(L):
 R={}
 for x in L:
  while x:
   k=x.bit_length()-1
   if k in R:x^=R[k]
   else:R[k]=x;break
 return len(R)
def xor(L):
 z=0
 for u in L:z^=u
 return z
def rrefs(n,d):
 for P in combinations(range(n),d):
  H=[(i,j)for i,u in enumerate(P)for j in range(u+1,n)if j not in P]
  B=[1<<u for u in P]
  for z in range(1<<len(H)):
   if z:
    i,j=H[(z&-z).bit_length()-1];B[i]^=1<<j
   yield tuple(B)
def matrix(A,B,n):
 return [xor(B[i]for i in range(n)if u>>i&1)for u in A]
def square(S,Q,k):
 n=len(S)
 assert rr(S)==n
 J=[s|(1<<(i+n))for i,s in enumerate(S)]
 for h in range(n):
  t=next(i for i in range(h,n)if J[i]>>h&1)
  J[t],J[h]=J[h],J[t]
  for j in range(n):
   if j!=h and J[j]>>h&1:J[j]^=J[h]
 E=[u>>n for u in J]
 M=matrix(Q,E,n)
 return M,matrix(M,M,n)
def transpose(L,n):
 return [sum((u>>j&1)<<i for i,u in enumerate(L))for j in range(n)]
def diagfail(B):
 assert len(B)==2
 A,C=B
 D=A+C
 b=rr(transpose(D,8))
 c=rr(D)
 if b!=c:return None
 n=b
 if not n:return None
 J=[]
 for i in range(8):
  U=[row[i]for row in B]
  if rr(J+[(U[0]|(U[1]<<8))])>len(J):J.append(U[0]|(U[1]<<8))
 K=[]
 for j in range(8):
  U= xor(1<<i for i,row in enumerate(J)if row>>j&1)| (xor(1<<i for i,row in enumerate(J)if row>>(j+8)&1)<<n)
  if rr(K+[U])>len(K):K.append(U)
 A=[[xor(1<<j for j,v in enumerate(K)if v>>(i+a*n)&1)for i in range(n)]for a in range(2)]
 for i, S in enumerate(A+[list(x^y for x,y in zip(*A))]):
  if rr(S)==n:
   M,M2=square(S,A[i!=1],n)
   return (n,M!=M2,M,M2)
 return None
def ko(B,q):
 d=len(B);L={u:j for j,u in enumerate(u for u in range(1<<d)if u.bit_count()==q)}
 R=[]
 for u in range(1<<d):
  if u.bit_count()!=q+1:continue
  for i in range(8):
   w=0
   for a in range(d):
    if u>>a&1:w|=B[a][i]<<(8*L[u^(1<<a)])
   R.append(w)
 return rr(R)
best_all=[];witnesses=[]
for a in range(3):
 M=[[0]*8 for _ in range(8)]
 for i,j,k in product(range(8),repeat=3):
  v=(i,j,k);M[v[a]][v[(a+1)%3]]|=((T[i][j]>>k)&1)<<v[(a+2)%3]
 S=[[xor(M[i][j]for i in range(8)if x>>i&1)for j in range(8)]for x in range(256)]
 act=[sum(any((u&w).bit_count()%2 for w in s[a][1])<<i for i,s in enumerate(C))for u in range(256)]
 for d in (1,2,3,4,5,6,7):
  h=Counter();L=[]
  for B in rrefs(8,d):
   f=0
   for b in B:f|=act[b]
   k=f.bit_count();h[k]+=1
   if not L or k<L[0][0]:L=[]
   if not L or k<=L[0][0]:L.append((k,B,f))
   if d==2 and k<=8:
    z=diagfail([S[b]for b in B])
    if z and z[0]==k and z[1]:
     witnesses.append((a,B,f,z))
  def info(t):
   k,B,f=t
   q=[S[b]for b in B]
   return dict(B=B,live=[i for i in range(16)if f>>i&1],flat=[rr(sum([m[p0]<<(8*i)for i,m in enumerate(q)])for p0 in range(8)),rr(sum([transpose(m,8)[q0]<<(8*i)for i,m in enumerate(q)])for q0 in range(8))],
               kr=ko(q,(d-1)//2))
  R=[info(t)for t in L]
  print(a,d,'min live',L[0][0],'achieved',len(R),'example',R[0],flush=True)
  best_all.append(dict(a=a,d=d,active_hist=h,best=R))
print('matrix pencil rank-gap candidates',len(witnesses),flush=True)
(p/'scout_F427_arc_restrictions.json').write_text(json.dumps(dict(best=best_all,gap_witnesses=witnesses),indent=2)+'\n')
