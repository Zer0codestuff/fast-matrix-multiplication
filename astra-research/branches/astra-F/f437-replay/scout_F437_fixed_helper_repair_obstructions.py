"""Exact uniqueness and finite-field residual tests for integer17 repairs of three fractional atoms."""
from itertools import product,combinations
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
F=[[[Q(v)for v in a]for a in s]for s in D['ambient']]
frac=tuple(i for i,v in enumerate(D['integral_atoms'])if not v)
assert frac==(0,3,12)
H=[i for i in range(17)if i not in frac]
def rank(A):
 D={}
 for q in A:
  p0=list(q)
  for i in range(len(p0)):
   t=p0[i]
   if not t:continue
   if i in D:p0=[v-t*x for v,x in zip(p0,D[i])]
   else:D[i]=[v/t for v in p0];break
 return len(D)
ranks={0:[0,0,0]}
def mr(K):
 s=sum(1<<j for j in K)
 if s not in ranks:ranks[s]=[rank(F[i][a]for i in K)for a in range(3)]
 return ranks[s]
def unique(K):
 d=len(K);R=mr(K)
 for a in range(3):
  if R[a]!=d:continue
  b,c=(a+1)%3,(a+2)%3
  if all(sum(mr(L)[i]for i in (b,c))>=len(L)+2 for l in range(2,d+1)for L in combinations(K,l)):
   return a
 return None
V=list(product(range(16),repeat=3))
P=[[prod(s[a][t[a]]for a in range(3))for t in V]for s in F]
R0=[sum(P[q][i]for q in frac)for i in range(4096)]
assert all(x.denominator==1 for x in R0)
V={t:i for i,t in enumerate(V)}
def row_basis(L,p):
 P={};J=[]
 for j,w in enumerate(L):
  w=list(w)
  for i in range(len(w)):
   c=w[i]
   if not c:continue
   if i in P:w=[(x-c*y)%p for x,y in zip(w,P[i])]
   else:P[i]=[x*pow(c,-1,p)%p for x in w];J.append(j);break
 return J
def field_test(K,prime):
 n=len(K)
 M=[int(R0[i]+sum(P[q][i]for q in K if q not in frac))%prime for i in range(4096)]
 # Work in the true modular Tucker supports, using physical coordinate projections.
 U=[]
 for a in range(3):
  L=[]
  for t in range(16):
   A=[]
   for u,v in product(range(16),repeat=2):
    k=[0]*3;k[a]=t;k[(a+1)%3]=u;k[(a+2)%3]=v
    A.append(M[V[tuple(k)]])
   L.append(A)
  U.append(row_basis(L,prime))
 for a in range(3):
  if len(U[a])!=n:continue
  b,c=(a+1)%3,(a+2)%3
  L=[]
  for t in U[a]:
   A=[]
   for u,v in product(U[b],U[c]):
    k=[0]*3;k[a]=t;k[b]=u;k[c]=v
    A.append(M[V[tuple(k)]])
   L.append(A)
  W=[]
  l=len(U[b]);m=len(U[c])
  for j in range(n):
   for r in product(range(prime),repeat=n-j-1):
    x=[0]*j+[1]+list(r)
    A=[sum(k*v for k,v in zip(x,u))%prime for u in zip(*L)]
    # For rank one, all rows must be scalar multiples of a nonzero row.
    i=next((k for k,z in enumerate(A)if z),None)
    assert i is not None
    h=i//m;v=i%m;p0=A[i]
    if all((A[k*m+j]*p0-A[k*m+v]*A[h*m+j])%prime==0 for k,j in product(range(l),range(m))):
     W.append(x)
     if len(row_basis(W,prime))==n:break
   if len(row_basis(W,prime))==n:break
  if len(row_basis(W,prime))<n:return a,len(W)
 return None
result={}
for m in range(1,4):
 H0=[];C=Counter()
 for J in combinations(H,m):
  K=tuple(sorted(frac+J))
  u=unique(K)
  if u is not None:C['rank-one dyad rigidity over Q']+=1;continue
  if m<=2:
   ruled=False
   for p0 in (3,5,7):
    r=field_test(K,p0)
    if r:C[f'F{p0} pairspan rank1 ray defect']+=1;ruled=True;break
   if ruled:continue
  C['unresolved']+=1;H0.append(J)
 print(m,C,H0[:16],flush=True)
 result[m]=dict(count=C,unresolved=H0)
(p/'scout_F437_fixed_helper_repair_obstructions.json').write_text(json.dumps(result,indent=2)+'\n')
