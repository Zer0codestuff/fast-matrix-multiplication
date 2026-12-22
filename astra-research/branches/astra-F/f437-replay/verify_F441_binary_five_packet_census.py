"""Enumerate exact binary five-slot repair packets by saturated central exterior map."""
from itertools import product
from fractions import Fraction as Q
from math import prod
from collections import Counter
from pathlib import Path
import json
p=Path(__file__).parent
D=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
F=[[[Q(v)for v in a]for a in s]for s in D['ambient']]
frac=[i for i,b in enumerate(D['integral_atoms'])if not b]
P0=p.parent/'f427-replay'/'verify_F427_saturated_three_slice_exact_rank.py'
src=P0.read_text();src=src[src.index('def xor('):src.index('Y=[]\nfor record')]
H=globals().copy();exec(compile(src,str(P0),'exec'),H)
xor,pivot,rr,span,tt,inv,subvector,action,wedge,root_graph,color=[H[k]for k in ('xor','pivot','rr','span','tt','inv','subvector','action','wedge','root_graph','color')]
def compress(R):
 X=[];M=[]
 for a in range(3):
  C=[0]*256
  for i,j,k in R:
   u=(i,j,k);C[16*u[(a+1)%3]+u[(a+2)%3]]^=1<<u[a]
  P,J=pivot(tt(C,16))
  X.append(J)
 dims=list(map(len,X))
 C=[]
 for i in X[0]:
  C.append([sum(int((i,j,k)in R)<<z for z,k in enumerate(X[2]))for j in X[1]])
 return dims,X,C

def all_cliques(N,k):
 nodes=0;out=[]
 def dfs(t,R):
  nonlocal nodes
  nodes+=1
  if len(R)==k:out.append(sorted(R));return
  if t.bit_count()<k-len(R):return
  L=color(t,N)
  if len(L)<k-len(R):return
  for i in range(len(L)-1,-1,-1):
   if i+1<k-len(R):return
   for v in L[i]:
    t^=1<<v
    dfs(t&N[v],R+[v])
 dfs((1<<len(N))-1,[])
 return out,nodes
def kv(A,b,c):
 d=len(A);H=[u for u in range(1<<d)if u.bit_count()==2]
 R=[]
 for u in H:
  for i in range(b):
   R.append(sum(A[a][i]<<(c*((u^(1<<a)).bit_length()-1))for a in range(d)if (u>>a)&1))
 return R
def wedge(w,d,H):
 return [sum(((w>>((u^(1<<a)).bit_length()-1))&1)<<i for i,u in enumerate(H)if u>>a&1)for a in range(d)]
def lift(z,u,n):return sum(u<<(n*i)for i in range(z.bit_length())if (z>>i)&1)
V=list(product(range(16),repeat=3))
Y=[]
for h in ((1,7),(1,9),(7,9)):
 J=frac+list(h)
 R=[sum(prod(F[q][a][x[a]]for a in range(3))for q in J)for x in V]
 assert all(z.denominator==1 for z in R)
 Dm=[(x,z.numerator)for x,z in zip(V,R)if z]
 D2={x for x,z in Dm if z%2}
 dm,X,A0=compress(D2)
 print(h,dm,X,flush=True)
 ok=False
 for a in range(3):
  d=dm[a];H0=[u for u in range(1<<d)if u.bit_count()==2]
  b,c=(a+1)%3,(a+2)%3
  n,m=dm[b],dm[c]
  A=[]
  for i in X[a]:
   rows=[]
   for j in X[b]:
    z=0
    for v,k in enumerate(X[c]):
     xyz=[0]*3
     xyz[a],xyz[b],xyz[c]=i,j,k
     z|=int(tuple(xyz)in D2)<<v
    rows.append(z)
   A.append(rows)
  K=kv(A,n,m)
  Rr,I=pivot(K);im,J0=pivot(tt(K,d*m))
  print('mode',a,'rank K',len(I),flush=True)
  rk=d-1
  if len(I)!=5*rk:continue
  U0=inv([subvector(K[i],J0)for i in I])
  G=[0]*(d*m)
  for j,w in zip(J0,U0):G[j]=sum(((w>>k)&1)<<i for k,i in enumerate(I))
  assert tt([action(K,action(G,c)) for c in tt(K,d*m)],d*m)==K
  Uc=[];Vc=[];Z=[]
  for y in range(1,1<<d):
   W=wedge(y,d,H0);ib=pivot(W)[1]
   col=[W[j]for j in ib]
   assert len(col)==rk
   V0=[]
   for w in W:
    V0.append(next(x for x in range(1<<rk)if xor(v for j,v in enumerate(col)if x>>j&1)==w))
   rows=tt(V0,rk)
   bs=[(u,[lift(w,u,n)for w in col])for u in range(1,1<<n)]
   cs=[(v,[lift(w,v,m)for w in rows])for v in range(1,1<<m)]
   bs=[(u,tuple(action(G,x)for x in Z0))for u,Z0 in bs if all(span(im,x)for x in Z0)]
   cs=[(v,Z0)for v,Z0 in cs if all(span(Rr,x)for x in Z0)]
   for u,U1 in bs:
    for v,V1 in cs:
     if all((x&z).bit_count()%2==int(i==j)for i,x in enumerate(V1)for j,z in enumerate(U1)):
      Uc.append(U1);Vc.append(V1);Z.append((y,u,v))
  Q1=root_graph(Uc,Vc)
  W,nodes=all_cliques(Q1,5)
  M=[]
  for sol in W:
   atoms=[Z[i]for i in sol]
   assert all(int(A[i][j]>>k&1)==xor((x>>i&1)&(y>>j&1)&(z>>k&1)for x,y,z in atoms)for i,j,k in product(range(d),range(n),range(m)))
   U=[]
   for atom in atoms:
    f=[0]*3
    f[a],f[b],f[c]=atom
    U.append(f)
   M.append(U)
  print(h,'atoms',len(Z),'edges',sum(x.bit_count()for x in Q1)//2,'solutions',len(M),'nodes',nodes,flush=True)
  Y.append(dict(helpers=h,current_slots=J,dims=dm,projection=X,mode=a,solutions=M,nodes=nodes,projected=[int(Dm0)for Dm0 in (sum(prod(F[q][a][t[a]]for a in range(3))for q in J)for t in product(*X))]))
  ok=True
  break
 if not ok:print('no saturating mode',h,flush=True)
(p/'verify_F441_binary_five_packet_census.json').write_text(json.dumps(Y,indent=2)+'\n')
