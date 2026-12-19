"""Exact search for odd-prime divisibility of integer-ray contexts in dimension three."""
from itertools import product,combinations
from math import gcd
from pathlib import Path
from collections import Counter
import json,sys

def prim(x):
 d=gcd(*x)
 if not d:return ()
 z=tuple(a//d for a in x)
 return z if next(t for t in z if t)>0 else tuple(-t for t in z)

def graph(N):
 V=sorted(set(prim(z)for z in product(range(-N,N+1),repeat=3))-{()});D={x:i for i,x in enumerate(V)};Q=set()
 for i,u in enumerate(V):
  x,y,z=u
  for j in range(i+1,len(V)):
   a,b,c=V[j]
   if x*a+y*b+z*c:continue
   k=D.get(prim((y*c-z*b,z*a-x*c,x*b-y*a)),-1)
   if k>j:Q.add((i,j,k))
 return V,sorted(Q)

def find(V,Q,q):
 n=len(V);P={};Pi={}
 for i,z in enumerate(Q):
  a={j:1 for j in z};a[n]=1;u={i:1}
  while a:
   k=min(a);c=a[k]
   if k not in P:
    w=pow(c,-1,q);P[k]={j:val*w%q for j,val in a.items()};Pi[k]={j:val*w%q for j,val in u.items()};break
   for X,Y in ((a,P[k]),(u,Pi[k])):
    for j,b in Y.items():
     w=(X.get(j,0)-c*b)%q
     if w:X[j]=w
     else:X.pop(j,None)
 if n not in P:return None,len(P)
 assert P[n]=={n:1};A=Pi[n];C=Counter()
 for i,w in A.items():
  for x in Q[i]:C[x]+=w
 assert all(v%q==0 for v in C.values()) and sum(A.values())%q==1
 return dict(contexts=sum(A.values()),rays=len(C),max_ray_multiplicity=max(C.values()),winner=[[w,[V[j]for j in Q[i]]]for i,w in sorted(A.items())]),len(P)
if __name__=='__main__':
 N=int(sys.argv[1]);V,Q=graph(N);out=[]
 for q in map(int,sys.argv[2:]):
  J,r=find(V,Q,q);out.append(dict(prime=q,rays=len(V),orthogonal_contexts=len(Q),rank=r,certificate=J));print(q,len(V),len(Q),r, J and J['contexts'],file=sys.stderr,flush=True)
 print(json.dumps(out,indent=2))
