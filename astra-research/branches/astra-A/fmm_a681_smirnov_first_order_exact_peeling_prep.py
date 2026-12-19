"""Form exact physical leading error and regular-repair tangent columns."""
import json,itertools,collections
from fractions import Fraction
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
R=json.load(open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json'));S=R['terms'];J=R['by_power']['1']
def lift(v,L):return [sum(a*u[j]for a,u in zip(v,L)if a)for j in range(len(L[0]))]
def supp(v):return [(j,x)for j,x in enumerate(v)if x]
def col(L,i):return [row[i]for row in L]
def narrow(L,s,w):return L[w*s:w*s+s]
def lead(q):
 b=min(d for z in q for d,v in z)
 return b,[sum(v for d,v in z if d==b)for z in q]
DATA=[]
for block in range(4):
 U=narrow(P[0],6,block); V=narrow(P[1],9,block)if block<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 W=narrow(P[2],6,block)
 D=(W,V,U);A0=[]
 # Leave the native fifteen terms of this block out; all others are regular anchors.
 indices=Q['cores'][block]['slots'];assert len(indices)==15
 for i in range(313):
  if i not in indices:A0.append(tuple(O[k][i]for k in 'uvw'))
 Assert=[]
 for u,v,w in S:
  a,p=lead(u);b,q=lead(v);c,r=lead(w)
  assert a+b+c<1
  A0.append((lift(r,W),lift(q,V),lift(p,U)))
 H=collections.Counter()
 for u,v,w,z in J:
  for (a,x),(b,y),(c,w0)in itertools.product(supp(W[w]),supp(V[v]),supp(U[u])):H[a,b,c]+=z*x*y*w0
 E=[(*k,v)for k,v in sorted(H.items())if v]
 # Ambient first derivative of the exact native local MM tensor, one arbitrary change per compact basis column.
 T=collections.defaultdict(collections.Counter)
 for i,j,k in itertools.product(range(3),range(3),range(2)):
  a=(2*j+k,3*i+j,2*i+k)
  for q in range(3):
   for (u,x),(v,y)in itertools.product(supp(D[(q+1)%3][a[(q+1)%3]]),supp(D[(q+2)%3][a[(q+2)%3]])):
    T[q,a[q]][u,v]+=x*y
 Ambient=[(q,[(i,j,v)for(i,j),v in sorted(E.items())if v])for(q,k),E in sorted(T.items())]
 fn=f'FMM-A681-Smirnov-first-order-block{block}.txt'
 with open(fn,'x')as f:
  print(298,14,49,63,63,file=f)
  for t in A0:
   for z in t:
    P1=supp(z);print(len(P1),*(i for u in P1 for i in u),file=f)
  print(len(Ambient),file=f)
  for q,L in Ambient:print(q,len(L),*(z for t in L for z in t),file=f)
  print(len(E),file=f)
  for t in E:print(*t,file=f)
 DATA.append(dict(block=block,source=fn,first_order_nonzero=len(E),ambient=len(Ambient),regular_anchor_count=298,minimum_term_degrees=[sum(lead(q)[0]for q in t)for t in S]))
with open('FMM-A681-Smirnov-first-order-prep.json','x')as f:json.dump(DATA,f,indent=2);f.write('\n')
print(DATA)
