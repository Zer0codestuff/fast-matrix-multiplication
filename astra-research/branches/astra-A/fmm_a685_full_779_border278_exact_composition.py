"""Independent raw Laurent expansion of the 278-term uneven Smirnov/Bini composition."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from functools import reduce
import json,re,math,hashlib
root='https://raw.githubusercontent.com/arbenson/fast-matmul/132358be7a6a/codegen/algorithms/'
slots=[(0,1),(1,2),(0,2)]
def parse(s):
 R={}
 for m in s.strip('()').split('+'):
  z=re.fullmatch(r'(-?)([0-9]*)(x(?:[0-9]+)?i?)?',m);assert z,s
  sign,q,x=z.groups()
  k=int((x or 'x0')[1:].rstrip('i')or '1')*(-1 if x and x.endswith('i')else 1)
  c=int(q or '1')*(-1 if sign else 1)
  if c:R[k]=R.get(k,0)+c
 return [(k,c)for k,c in sorted(R.items())if c]
def load(name,d):
 p=Path('tmp/apa')/name
 A=[[]]
 for l in p.read_text().splitlines():
  if l.startswith('#'):
   if A[-1]:A.append([])
  elif l.strip():A[-1].append([parse(x)for x in l.split()])
 if not A[-1]:A.pop()
 assert len(A)==3 and [len(q)for q in A]==[d[i]*d[j]for i,j in slots]
 return list(zip(*(list(zip(*U))for U in A)))
def orientation(T,d,D):
 g=next(q for q in __import__('itertools').permutations(range(3))if tuple(d[i]for i in q)==D)
 R=[]
 for S in T:
  X=[]
  for a,b in slots:
   i,j=g[a],g[b];k=slots.index(tuple(sorted((i,j))))
   if i<j:X.append(S[k])
   else:X.append(tuple(S[k][y*d[i]+x]for x in range(d[i])for y in range(d[j])))
  R.append(tuple(X))
 return R
def coefs(T):
 Y=defaultdict(Counter)
 for Z in T:
  U=[[(i,t)for i,t in enumerate(x)if t]for x in Z]
  for (i,u),(j,v),(k,w)in product(*U):
   for (a,x),(b,y),(c,z)in product(u,v,w):Y[a+b+c][i,j,k]+=x*y*z
 return {d:{k:x for k,x in C.items()if x}for d,C in Y.items()if any(C.values())}
def target(D):
 a,b,c=D
 return {(i*b+k,k*c+j,i*c+j):1 for i,k,j in product(range(a),range(b),range(c))}
names=[('smirnov333-20-182-approx',(3,3,3)),('smirnov233-14-108-approx',(2,3,3)),('bini223-10-52-approx',(2,2,3))]
F={d:load(n,d)for n,d in names};W={}
for n,d in names:
 C=coefs(F[d]);assert min(C)==0 and C[0]==target(d)
 W[d]=max(C)
D=(7,9,7);parts=((3,2,2),(3,3,3),(2,3,2));outer=F[3,3,3]
def off(A):
 n=0;C=[]
 for v in A:C.append(n);n+=v
 return C
Off=list(map(off,parts))
def shape(f):
 lim=[]
 for a in range(3):
  v=[]
  for (i,j),q in zip(slots,f):
   if a not in (i,j):continue
   v.append(max(parts[a][k//3 if a==i else k%3]for k,t in enumerate(q)if t))
  lim.append(min(v))
 return tuple(lim)
def build(f,Z,d,M):
 T=[]
 for (a,b),A,B in zip(slots,f,Z):
  R=[Counter()for _ in range(D[a]*D[b])]
  for o,Q in enumerate(A):
   if not Q:continue
   x,y=divmod(o,3)
   for i,L in enumerate(B):
    if not L:continue
    j,k=divmod(i,d[b])
    if j>=parts[a][x]or k>=parts[b][y]:continue
    u=Off[a][x]+j;v=Off[b][y]+k;p=u*D[b]+v
    for(e,a0),(f,b0)in product(Q,L):R[p][e+M*f]+=a0*b0
  T.append(tuple([(e,v)for e,v in sorted(x.items())if v]for x in R))
 return tuple(T)
def naive(d):
 a,b,c=d;S=[]
 for i,k,j in product(range(a),range(b),range(c)):
  Z=[[[]for _ in range(d[p]*d[q])]for p,q in slots]
  for q,p in enumerate((i*b+k,k*c+j,i*c+j)):Z[q][p]=[(0,1)]
  S.append(Z)
 return S
N=[];T=[];hist=Counter()
mins=[sum(min(e for q in A for e,a in q)for A in f)for f in outer];m=1-min(mins)
for f in outer:
 d=shape(f);z=tuple(sorted(d));G=orientation(F[z],z,d);hist[z]+=1
 T.extend(build(f,Z,d,m)for Z in G)
 N.extend(build(f,Z,d,1)for Z in naive(d))
print('INNER',hist,'rank budget',len(T),'inner exponent',m,'outer term valuations',min(mins),max(mins),flush=True)
assert len(T)==278
U=coefs(N);assert min(U)==0 and U[0]==target(D)
V=coefs(T)
assert min(V)==0 and V[0]==target(D)
# The intended global shape is reached by the fixed cyclic permutation 7×9×7 -> 7×7×9.
T=orientation(T,D,(7,7,9))
W0=coefs(T);assert min(W0)==0 and W0[0]==target((7,7,9))
discarded=sorted(W0)
Q={d:(len(v),reduce(math.gcd,map(abs,v.values()),0))for d,v in W0.items()}
print('RESULT',min(k for k in W0 if k>0),max(W0),Q,flush=True)
with open('FMM-A685-full-779-border278-exact-composition.json','x')as f:
 json.dump(dict(shape=[7,7,9],rank_budget=278,outer_partition=parts,inner_by_shape={str(k):v for k,v in hist.items()},substitution_exponent=m,
   error_order=min(k for k in W0 if k>0),error_degree=max(W0),coefficient_audit=Q,all_194481_coordinates_checked=True,
   algebraic_coefficients='integer Laurent',formula_urls=[root+n for n,d in names],
   sha=[hashlib.sha256((Path('tmp/apa')/n).read_bytes()).hexdigest()for n,d in names],terms=T),f,separators=(',',':'));f.write('\n')
