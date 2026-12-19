"""Exact rational elimination of all non-positive Laurent coefficients BEFORE the global tensor equations.

Separate the physical complement of each native factor space. Every perturbation
column has native factors on its two unchanged axes, so the resulting one-complement
subproblems do not mix with each other or the joint all-native piece.
"""
from collections import Counter
import itertools,json,functools,math
from flint import fmpz_mat
F=json.load(open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json'))
S=[T[::-1]for T in F['terms']]
D=tuple(map(len,S[0])); MIN=-3
E=Counter({(w,v,u):x for u,v,w,x in F['by_power']['1']})
def product(L):return list(itertools.product(*L))
def prep(mode,axis):
 K=(0,1,2)if axis is None else tuple(j for j in range(3)if j!=axis)
 Z=product([range(D[k])for k in K])
 lookup={z:i for i,z in enumerate(Z)}; M=len(Z);A=[]
 for T in S:
  v=[min(e for w in q for e,x in w)for q in T];m0=sum(v)
  for k in (range(3)if axis is None else [axis]):
   helper=[[(e,i,x)for i,q in enumerate(T[j])for e,x in q] for j in range(3)if j!=k]
   a=0 if mode==3 else (1 if mode<0 or mode==k else 1-m0)
   for de in range(a,2-m0):
    for x in range(D[k]if axis is None else 1):
     B=[0]*(M*(2-MIN))
     for (i,u,p),(j,w,q)in itertools.product(*helper):
      d=v[k]+de+i+j
      if d>1:continue
      z=[u,w]
      if axis is None:z.insert(k,x)
      B[(d-MIN)*M+lookup[tuple(z)]]+=p*q
     A.append(B)
 return A,Z
def primitive(V):
 g=functools.reduce(math.gcd,map(abs,V),0)
 assert g>0
 sign=1 if next(x for x in V if x)>0 else -1
 return [sign*x//g for x in V]
def comp(A,Z):
 m=len(Z);n=m*(1-MIN)
 B=fmpz_mat(A);R,c,q=B.rref()
 O=[];L=0
 for i in range(q):
  j=next(j for j in range(n+m)if R[i,j])
  if j<n:L+=1;continue
  C=primitive([int(R[i,j])for j in range(n,n+m)])
  O.append([(*z,x)for z,x in zip(Z,C)if x])
 return L,len(O),O
O=[]
for mode in [-1,0,1,2,3]:
 rank=[]
 for axis in [None,0,1,2]:
  A,Z=prep(mode,axis);l,h,R=comp(A,Z)
  rank.append(dict(axis=axis,variables=len(A),low_rank=l,high_rank=h,high_generators=R))
  print(mode,axis,'vars',len(A),'rank low/high',l,h,flush=True)
  if axis is None:
   m=len(Z);H=fmpz_mat(A+[[0]*(m*(1-MIN))+[E[z]for z in Z]])
   v=H.rank();assert v in (l+h,l+h+1)
   print('pure local first error in image',v==l+h,flush=True)
   rank[-1]['first_error_in_image']=v==l+h
 O.append(dict(mode=mode,results=rank))
with open('FMM-A688-Smirnov-multilayer-compact.json','x')as f:json.dump(O,f,separators=(',',':'));f.write('\n')
