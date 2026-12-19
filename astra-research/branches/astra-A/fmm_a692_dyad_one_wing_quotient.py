"""One- and two-sided wing space: quotient the fixed 298 paired factors by native spaces."""
import json,collections,itertools,math
from fractions import Fraction
from flint import fmpz_mat
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
D=[49,63,63]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def quot(L):
 R,d,r=fmpz_mat(L).rref();assert r==len(L)
 P=[next(j for j in range(R.ncols())if R[i,j])for i in range(r)];assert all(R[i,j]==d for i,j in enumerate(P))
 def push(U):
  V=[d*x for x in U]
  for i,j in enumerate(P):
   if U[j]:
    for k in range(j,len(V)):V[k]-=R[i,k]*U[j]
  assert not any(V[j]for j in P)
  return [int(x)for x in V]
 return push
def supp(V):return [(i,v)for i,v in enumerate(V)if v]
def pair(u,V,n):return {i*n+j:v*w for i,v in supp(u)for j,w in supp(V)}
def pivot(A,p):
 K={};source=[]
 for idx,V in enumerate(A):
  W={i:x%p for i,x in V.items()if x%p}
  while W:
   i=min(W);x=W[i]
   if i not in K:
    inv=pow(x,-1,p);K[i]={j:inv*y%p for j,y in W.items()};source.append(idx);break
   for j,y in K[i].items():
    z=(W.get(j,0)-x*y)%p
    if z:W[j]=z
    elif j in W:del W[j]
 return sorted(K),source
F=[]
for B in range(4):
 L=loc(B);M=[quot(V)for V in L];ids=[i for i in range(313)if i not in Q['cores'][B]['slots']]
 V={i:[O[k][i]for k in 'uvw']for i in ids};W={i:[m(u)for m,u in zip(M,V[i])]for i in ids}
 for ax in range(3):
  a,b=[j for j in range(3)if j!=ax]
  U=[]
  for mask in [1,2,3]:
   p={i:pair((W if mask&1 else V)[i][a],(W if mask&2 else V)[i][b],D[b])for i in ids}
   # For mask=1 or 2, the kernel is the full single wing in the projected mode;
   # for 3 it is the entire sum of two wings, orientations may differ by term.
   P0,S=pivot(list(p.values()),65521);P1,T=pivot(list(p.values()),65519)
   assert len(S)==len(T)
   c0=[i for j,i in enumerate(ids)if j not in S];ss=[ids[j]for j in S]
   link=[]
   if c0:
    G=fmpz_mat([[p[i].get(j,0)for i in ss]for j in P0]);V0=fmpz_mat([[p[i].get(j,0)for i in c0]for j in P0]);Y=G.solve(V0)
    for k,i in enumerate(c0):
     C=collections.Counter()
     for j,u in enumerate(ss):
      if Y[j,k]:
       for z,w in p[u].items():C[z]+=Y[j,k]*w
     assert {z:w for z,w in C.items()if w}==p[i]
     link.append({**{u:str(-Y[j,k])for j,u in enumerate(ss)if Y[j,k]},i:'1'})
   print(B,ax,mask,'rank',len(S),'contacts',len(link),'contact supports',[len(Z)for Z in link],flush=True)
   U.append(dict(mask=mask,rank=len(S),contacts=link,pivot_rows=P0,anchor_pivot_indices=ss))
  F.append(dict(block=B,free_axis=ax,results=U))
with open('FMM-A692-dyad-one-wing-quotient.json','x')as f:json.dump(F,f,separators=(',',':'));f.write('\n')
