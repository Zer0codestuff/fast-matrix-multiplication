"""Exploit exact Koszul saturation of 3 x 8 x 8 crops of the binary D961 core."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
p=Path(__file__).parent
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
SS=json.loads((p.parent/'f425-replay/scout_F427_arc_restrictions.json').read_text())
X=json.loads((p.parent/'f425-replay/scout_F427_core_arc_jets.json').read_text())
def xor(L):
 z=0
 for u in L:z^=u
 return z
def pivot(L):
 R={};V=[]
 for j,x in enumerate(L):
  while x:
   k=x.bit_length()-1
   if k in R:x^=R[k]
   else:R[k]=x;V.append(j);break
 return R,V
def span(R,x):
 while x:
  k=x.bit_length()-1
  if k not in R:return False
  x^=R[k]
 return True
def tt(L,n):
 return [sum((u>>j&1)<<i for i,u in enumerate(L))for j in range(n)]
def rr(L):return len(pivot(L)[1])
def inv(M):
 n=len(M)
 R=[u|1<<(i+n) for i,u in enumerate(M)]
 for j in range(n):
  t=next(i for i in range(j,n)if R[i]>>j&1);R[t],R[j]=R[j],R[t]
  for i in range(n):
   if i!=j and R[i]>>j&1:R[i]^=R[j]
 assert all(u&((1<<n)-1)==1<<i for i,u in enumerate(R))
 return [u>>n for u in R]
def lift(blocks,u):
 return sum(u<<(8*i) for i in range(3)if blocks>>i&1)
def koszul(B):
 R=[]
 for u in (3,5,6):
  for i in range(8):
   w=0
   for a in range(3):
    if u>>a&1:w|=B[a][i]<<(8*((u^(1<<a)).bit_length()-1))
   R.append(w)
 return R
def wedge(w):
 L=[]
 for a in range(3):
  b=1<<a
  L.append(sum(((w>>((u^b).bit_length()-1))&1)<<i for i,u in enumerate((3,5,6))if u&b))
 return L
def subvector(U,I):return sum(((U>>i)&1)<<j for j,i in enumerate(I))
def action(G,u):return sum((((u&v).bit_count()%2)<<j) for j,v in enumerate(G))
def adjacency(J,U,V):
 return all((a&b).bit_count()%2==0 for a,b in product(U,V))
def getK(a,B):
 M=[[0]*8 for _ in range(8)]
 for i,j,k in product(range(8),repeat=3):
  v=(i,j,k);M[v[a]][v[(a+1)%3]]|=((T[i][j]>>k)&1)<<v[(a+2)%3]
 return [[xor(M[i][j]for i in range(8)if x>>i&1)for j in range(8)]for x in B]
def root_graph(A,B):
 n=len(A)
 adj=[0]*n
 for i in range(n):
  for j in range(i):
   if all((u&v).bit_count()%2==0 for u,v in product(A[i],B[j])) and all((u&v).bit_count()%2==0 for u,v in product(A[j],B[i])):
    adj[i]|=1<<j;adj[j]|=1<<i
 return adj
def first(x):return (x&-x).bit_length()-1
def color(X,N):
 L=[]
 while X:
  C=[];Y=X
  while Y:
   j=first(Y);X^=1<<j;Y&=~((1<<j)|N[j]);C.append(j)
  L.append(C)
 return L
def clique(N,k):
 nodes=0
 def dfs(X,R):
  nonlocal nodes
  nodes+=1
  if len(R)==k:return R
  if X.bit_count()<k-len(R):return None
  L=color(X,N)
  if len(L)<k-len(R):return None
  for i in range(len(L)-1,-1,-1):
   if i+1<k-len(R):return None
   for v in L[i]:
    X^=1<<v
    Q=dfs(X&N[v],R+[v])
    if Q is not None:return Q
  return None
 Q=dfs((1<<len(N))-1,[])
 return Q,nodes

Y=[]
for record in SS['best']:
 if record['d']!=3:continue
 a=record['a']
 for item in record['best']:
  if len(item['live'])!=10:continue
  B=item['B'];A=getK(a,B);K=koszul(A)
  R,I=pivot(K); im,J=pivot(tt(K,24));assert len(I)==len(J)==20
  Q=inv([subvector(K[i],J)for i in I])
  G=[0]*24
  for j,w in zip(J,Q):G[j]=sum(((w>>k)&1)<<i for k,i in enumerate(I))
  assert tt([action(K,action(G,c)) for c in tt(K,24)],24)==K
  U=[];V=[];Z=[];alph={}
  for y in range(1,8):
   W=wedge(y);d,e=pivot(W)[1];u0,u1=W[d],W[e]
   w0=w1=0
   for i,w in enumerate(W):
    if w in (u0,u0^u1):w0|=1<<i
    if w in (u1,u0^u1):w1|=1<<i
   assert all(w==xor([u for m,u in [(w0,u0),(w1,u1)]if m>>i&1])for i,w in enumerate(W))
   bs=[(b,lift(u0,b),lift(u1,b))for b in range(1,256) if span(im,lift(u0,b))and span(im,lift(u1,b))]
   cs=[(c,lift(w0,c),lift(w1,c))for c in range(1,256) if span(R,lift(w0,c))and span(R,lift(w1,c))]
   alph[y]=[len(bs),len(cs)]
   for b,v0,v1 in bs:
    q0=action(G,v0);q1=action(G,v1)
    for c,w0,w1 in cs:
     if [(u&v).bit_count()%2 for u,v in product((w0,w1),(q0,q1))]==[1,0,0,1]:
      U.append([q0,q1]);V.append([w0,w1]);Z.append((y,b,c))
  N=root_graph(U,V)
  res,nodes=clique(N,10)
  H={'axis':a,'restriction':B,'koszul_rank':rr(K),'factor_alphabets':alph,'candidates':len(N),'edges':sum(x.bit_count()for x in N)//2,'ten_clique':res,'nodes':nodes}
  if res is not None:
   out=[Z[i]for i in res]
   assert all(((A[i][j]>>k)&1)==xor((x>>i&1)&(y>>j&1)&(z>>k&1)for x,y,z in out)for i,j,k in product(range(3),range(8),range(8)))
   H['rank10_terms']=out
  print(H,flush=True)
  Y.append(H)
(p/'verify_F427_saturated_three_slice_exact_rank.json').write_text(json.dumps(Y,indent=2)+'\n')
