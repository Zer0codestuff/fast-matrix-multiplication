#!/usr/bin/env python3
"""Literal square Laurent crops from two pinned integral ordinary sources."""
from collections import Counter,defaultdict
from itertools import product
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3];ONE=ROOT/'ultra1-square-seven'

def load(p):
 J=json.loads(p.read_text());n=(J.get('shape')or J['meta']['shape'])[0];R=[]
 for U in J['terms']:
  W=[]
  for v in U:W.append([(int(i),int(e),int(c))for i,F in v.items()for e,c in F.items()])
  R.append(W)
 return n,R

def kprod(A,B,n,m):
 d=n*m;R=[]
 for U,V in product(A,B):
  W=[]
  for F,G in zip(U,V):
   Z=defaultdict(int)
   for (k,a,b),(l,e,c) in product(F,G):
    z=(k//n*m+l//m)*d+(k%n*m+l%m);Z[z,a+e]+=b*c
   W.append([(i,e,c)for (i,e),c in Z.items()if c])
  R.append(W)
 return d,R

def atlas(S,n,k):
 from itertools import combinations
 T=list(combinations(range(n),k));M=set(T);N={t:set(t)for t in T};Q={}
 for m in range(3):
  for a,b in product(T,repeat=2):
   I,J=N[a],N[b];Q[m,a,b]=sum(1<<j for j,t in enumerate(S)if any(i//n in I and i%n in J for i,e,c in t[m]))
 C=Counter();best=len(S)+1;cases=[]
 for a,b,c in product(T,repeat=3):
  v=(Q[0,a,b]&Q[1,b,c]&Q[2,c,a]).bit_count();C[v]+=1
  if v<best:best=v;cases=[]
  if v==best:cases.append((a,b,c))
 return best,cases,C

def tape(S,n,C):
 k=len(C[0]);Q=[{x:i for i,x in enumerate(z)}for z in C]
 R=[]
 for V in S:
  U=[]
  for m,A in enumerate(V):
   x,y=Q[m],Q[(m+1)%3];U.append([(x[i//n]*k+y[i%n],e,c)for i,e,c in A if i//n in x and i%n in y])
  if all(U):R.append(U)
 return R

def verify(S,n):
 # Only possible nonpositive raw grades need checking here, including absent entries.
 E=defaultdict(int);lo=min(sum(min(e for i,e,c in F)for F in U)for U in S)
 for A,B,C in S:
  for (i,u,a),(j,v,b),(k,w,c)in product(A,B,C):
   if u+v+w<=0:E[(u+v+w,i,j,k)]+=a*b*c
 E={u:x for u,x in E.items()if x};can={(0,n*i+j,n*j+k,n*k+i):1 for i,j,k in product(range(n),repeat=3)}
 assert E==can,(n,len(E),len(can),list(E.keys()-can.keys())[:5]);return {'potential_grades':1-lo,'Brent_per_grade':n**6,'nonzeros':len(E)}

def main():
 p=ONE/'packet-compiler'/'laurent-verified-smirnov333-20-182-approx.json';n,A=load(p)
 q=ONE/'jet-cover'/'verified-rectangular-composed-6-cube-border140.json';m,B=load(q)
 assert n==3 and m==6;N,C=kprod(A,A,n,n);Z=[]
 for S,n,k in [(C,N,8),(C,N,7),(B,m,5),(B,m,4)]:
  c,P,H=atlas(S,n,k);T=tape(S,n,P[0]);assert c==len(T)
  b=verify(T,k);w=dict(source=n,target=k,source_rank=len(S),best=c,best_chart=P[0],best_charts=len(P),histogram=dict(sorted(H.items())),**b)
  Z.append(w);print(json.dumps(w,sort_keys=True),flush=True)
if __name__=='__main__':main()
