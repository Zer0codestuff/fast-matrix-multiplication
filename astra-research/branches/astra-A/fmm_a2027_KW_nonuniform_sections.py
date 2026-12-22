"""A2027: physical one-side projections; optimize every valid free coefficient section.
Free coefficient solving on the fixed dyad bank strictly contains the geometric
section extension (individual two-sided linear maps do not exhaust the model).
"""
from collections import Counter,defaultdict
from pathlib import Path
import math,json,itertools
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a1991_KW_verify_projection_aware_archives import read
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank

def tensor(F,m,k,p):
 Q={}
 for u,v,w in F:
  for i,j in itertools.product(inds(u),inds(v)):Q[i,j]=Q.get((i,j),0)^w
 return {s:t for s,t in Q.items()if t}

def normal_retract(u):
 j=(u&-u).bit_length()-1
 # C variables embed as E columns e_l. Because u_j=1, E plus u
 # is invertible. B quotient maps L on vectors subtracting u*x_j.
 J=[i for i in range(7)if i!=j]
 return (lambda v:sum((((v>>i&1)^((v>>j&1)*(u>>i&1)))<<a)for a,i in enumerate(J))),
 (lambda v:sum(((v>>i&1)<<a)for a,i in enumerate(J)))

def restr(F,u,h):
 j=(u&-u).bit_length()-1
 J=[i for i in range(7)if i!=j]
 tab=[sum((x>>i&1)<<a for a,i in enumerate(J))for x in range(128)]
 def lin(x,rigid):
  o=0
  for i in range(6):
   y=(x>>(i*7))&127
   if rigid and y>>j&1:y^=u
   o|=tab[y]<<(i*6)
  return o
 for U,V,W in F:
  V=lin(V,h==1);W=lin(W,h==2)
  if (V if h==1 else W):yield [U,V,W]

def dyad(a,b):
 z=0
 for i in inds(a):z^=b<<(36*i)
 return z

def nullspace(V):
 Q={};W=[]
 for i,x in enumerate(V):
  t=1<<i
  while x:
   k=x.bit_length()-1
   if k not in Q:Q[k]=x,t;break
   y,w=Q[k];x^=y;t^=w
  else:W.append(t)
 return W

def components(K,F):
 N=len(F);S=[i for i in range(N)]
 def root(x):
  while S[x]!=x:x=S[x]
  return x
 for k in K:
  q=list(inds(k));u=root(q[0])
  for x in q[1:]:S[root(x)]=u
 X=defaultdict(list)
 for i in sorted(set(i for w in K for i in inds(w))):X[root(i)].append(i)
 Y=defaultdict(list)
 for k in K:Y[root(next(iter(inds(k))))].append(k)
 return [(X[p],K0)for p,K0 in Y.items()]

def runs():
 P=['FMM-A1984-Lille-KauersWood-667-183-LRP.bz2']+[str(p)for p in sorted(Path('.').glob('FMM-A1990-KW-proj-aware-*.txt'))]
 for i,p in enumerate(P):
  F=data(p,(6,6,7))[0]if not i else read(Path(p))
  F=[[sum((int(z)%2)<<j for j,z in enumerate(v))for v in t]for t in F]
  assert tensor(F,6,6,7)=={(6*i+j,7*j+k):1<<(7*i+k)for i,j,k in itertools.product(range(6),range(6),range(7))}
  F=[t for t in F if all(t)]
  yield p,F

def main():
 R=[]
 for p,F in runs():
  for h in (1,2):
   g=3-h
   rays=Counter()
   for v in F:
    A=[(v[h]>>(7*i))&127 for i in range(6)];X=[a for a in A if a]
    if X and min(X)==max(X):rays[X[0]]+=1
   jobs=sorted(rays,key=lambda v:-rays[v])[:6]
   for u in jobs:
    T=list(restr(F,u,h));N=len(T);assert N==len(F)-rays[u]
    D=[dyad(t[0],t[h])for t in T];L=nullspace(D)
    C=components(L,T);profile=sorted([(len(x),len(y))for x,y in C],reverse=True)
    rr=dict(p=p,h=h,u=u,n=N,rank=N-len(L),components=profile)
    print(p.split('proj-aware-')[-1],h,u,N,N-len(L),profile,flush=True)
    R.append(rr)
 with Path('FMM-A2027-KW-free-coefficient-bank-census-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
