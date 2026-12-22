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
def ip(U,V):
 return [sum(((v&u).bit_count()%2)<<j for j,u in enumerate(U))for v in V]
def rk1(R):
 v=0
 for u in R:
  if not u:continue
  if not v:v=u
  elif v!=u:return False
 return True

Y=[]
for h in ((1,9),):
 J=frac+list(h)
 R=[sum(prod(F[q][a][x[a]]for a in range(3))for q in J)for x in V]
 assert all(z.denominator==1 for z in R)
 D2={x for x,z in zip(V,R)if z.numerator%2}
 dm,X,A0=compress(D2)
 assert dm==[4]*3
 for a in range(3):
  b,c=(a+1)%3,(a+2)%3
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
  K=kv(A,4,4)
  Rr,I=pivot(K);im,J0=pivot(tt(K,16))
  assert len(I)==len(J0)==14
  Q0=inv([subvector(K[i],J0)for i in I])
  G=[0]*16
  for j,w in zip(J0,Q0):G[j]=sum(((w>>k)&1)<<i for k,i in enumerate(I))
  assert tt([action(K,action(G,c)) for c in tt(K,16)],24)==K
  assert tt([action(G,action(K,c))for c in tt(G,24)],16)==G
  for side in ['image','row']:
   Uc=[];Vc=[];Z=[];D=[]
   for y in range(1,16):
    W=wedge(y,4,[u for u in range(16)if u.bit_count()==2]);ib=pivot(W)[1]
    col=[W[j]for j in ib]
    assert len(col)==3
    V0=[]
    for w in W:V0.append(next(x for x in range(8)if xor(v for j,v in enumerate(col)if x>>j&1)==w))
    rows=tt(V0,3)
    bs=[(u,[lift(w,u,4)for w in col])for u in range(1,16)]
    cs=[(v,[lift(w,v,4)for w in rows])for v in range(1,16)]
    if side=='image':bs=[(u,V0)for u,V0 in bs if all(span(im,x)for x in V0)]
    else:cs=[(v,V0)for v,V0 in cs if all(span(Rr,x)for x in V0)]
    for u,B0 in bs:
     B=[action(G,x)for x in B0]
     for v,R0 in cs:
      Q0=[x^(1<<i)for i,x in enumerate(ip(B,R0))]
      if rk1(Q0):
       Uc.append(B);Vc.append(R0);Z.append((y,u,v));D.append(Q0)
   N=[0]*len(Z)
   for i in range(len(Z)):
    for j in range(i):
     R0=[u|(v<<3)for u,v in zip(D[i],ip(Uc[j],Vc[i]))]+[u|(v<<3)for u,v in zip(ip(Uc[i],Vc[j]),D[j])]
     if rk1(R0):N[i]|=1<<j;N[j]|=1<<i
   W,nodes=all_cliques(N,5)
   M=[]
   for S in W:
    A0=[Z[i]for i in S]
    if not all(int(A[i][j]>>k&1)==xor((x>>i&1)&(y>>j&1)&(z>>k&1)for x,y,z in A0)for i,j,k in product(range(4),repeat=3)):continue
    U=[]
    for atom in A0:
     f=[0]*3;f[a],f[b],f[c]=atom;U.append(f)
    M.append(sorted(U))
   print(a,side,'candidates',len(Z),'edges',sum(q.bit_count()for q in N)//2,'cliques',len(W),'exact',len(M),'nodes',nodes,flush=True)
   Y.append(dict(a=a,side=side,nodes=nodes,candidates=len(Z),edges=sum(q.bit_count()for q in N)//2,cliques=len(W),exact=M,projection=X,dims=dm,current_slots=J,helpers=h,projected=[int(sum(prod(F[q][a][t[a]]for a in range(3))for q in J))for t in product(*X)]))
 assert all(not Y[j]['exact'] and Y[j+1]['exact']==Y[1]['exact']for j in range(0,6,2))
(p/'verify_F441_binary_five_defect_one_census.json').write_text(json.dumps(Y,indent=2)+'\n')
