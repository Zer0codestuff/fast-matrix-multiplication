"""Exact regular paired span versus unrestricted native pair spaces; explicit contacts and lift data."""
from itertools import product,combinations
from fractions import Fraction
import json,sys,math,collections
from flint import fmpz_mat
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
D=[49,63,63]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
L=list(map(loc,range(4)))
def supp(V):return [(i,v)for i,v in enumerate(V)if v]
def pair(u,V):
 return {i*D[b]+j:v*w for i,v in supp(u)for j,w in supp(V)}
def add(B,V):
 p=65521;Z={k:v%p for k,v in V.items()if v%p}
 while Z:
  i=min(Z);x=Z[i]
  if i not in B:
   y=pow(x,-1,p);B[i]={k:y*v%p for k,v in Z.items()};return i
  for k,v in B[i].items():
   w=(Z.get(k,0)-v*x)%p
   if w:Z[k]=w
   elif k in Z:del Z[k]
 return None
O0=[]
argc=max(1,int(sys.argv[1]))if len(sys.argv)>1 else 1
for B in combinations(range(4),argc):
 ignore=set(k for c in B for k in Q['cores'][c]['slots'])
 keep=[(i,tuple(O[k][i]for k in 'uvw'))for i in range(313)if i not in ignore]
 for axis in range(3):
  a,b=[j for j in range(3)if j!=axis]
  Reg=[pair(S[a],S[b])for i,S in keep]
  H={};V=[]
  for i,t in enumerate(Reg):
   if add(H,t)is not None:V.append(i)
  assert len(V)==len(Reg)
  whole={}
  AA=[[u for z in B for u in L[z][x]]for x in (a,b)]
  T=[pair(x,y)for x,y in product(*AA)]
  joins=[];J=H.copy()
  for i,t in enumerate(T):
   assert add(whole,t)is not None
   if add(J,t)is None:joins.append(i)
  print(B,axis,'reg',len(Reg),'native',len(T),'contacts',len(joins),flush=True)
  coeff=[]
  if joins:
   # Exact lift, independently matching all entries, certifies that mod-p dependence was real.
   piv=sorted(J);All0=Reg+[t for i,t in enumerate(T)if i not in joins]
   D0=fmpz_mat([[t.get(j,0)for t in All0]for j in piv])
   D1=fmpz_mat([[T[i].get(j,0)for i in joins]for j in piv]);K=D0.solve(D1)
   for k,i in enumerate(joins):
    S=collections.Counter()
    for j,t in enumerate(All0):
     if K[j,k]:
      for z,x in t.items():S[z]+=K[j,k]*x
    assert {z:v for z,v in S.items()if v}==T[i]
    rr={keep[r][0]:str(K[r,k])for r in range(len(keep))if K[r,k]}
    tt={j:str(-K[len(Reg)+h,k])for h,j in enumerate(j for j in range(len(T))if j not in joins)if K[len(Reg)+h,k]}
    tt[i]='1'
    coeff.append(dict(regular=rr,local=tt))
   print('  supports',[(len(z['regular']),len(z['local']))for z in coeff],flush=True)
  O0.append(dict(blocks=B,free_axis=axis,pair_dims=list(map(len,AA)),regular=len(Reg),local=len(T),intersect_dim=len(joins),joins=coeff))
with open(f'FMM-A691-local-dyad-intersections-{argc}-block.json','x')as f:json.dump(O0,f,indent=2);f.write('\n')
