#!/usr/bin/env python3
"""Exact pair contacts and small fixed-factor groups on the new sparse chart."""
from collections import Counter,defaultdict
import gzip,argparse,json
from functools import lru_cache

def read(f):
 h,n,m,p,r=f.readline().split();r=int(r);n=int(n)
 assert h=='FMMQ1' and m==p==str(n)
 T=[]
 for b,l in enumerate(f):
  s,den,*tp=map(int,l.split());assert den==1 and abs(s)==1
  i=0;z=[]
  for a in range(3):
   k=tp[i];assert k>0;i+=1
   s0=tp[i+1];assert abs(s0)==1;s*=s0
   A=tuple((u,v*s0)for u,v in zip(tp[i:i+2*k:2],tp[i+1:i+2*k:2]))
   assert len(A)==k and all(abs(v)==1 for _,v in A)
   z.append(A);i+=2*k
  assert i==len(tp);T.append((s,tuple(z)))
 assert len(T)==r
 return n,T

def merges(T,a):
    b,c=(a+1)%3,(a+2)%3
    P=defaultdict(list)
    for s,Z in T:P[Z[b],Z[c]].append((s,Z))
    new=[];merges=0;ty=Counter()
    for (U,V),L in P.items():
        if len(L)==1:new+=L;continue
        X=Counter()
        for s,Z in L:
            for i,v in Z[a]:X[i]+=s*v
        K=max(map(abs,X.values()),default=0)
        if K>=len(L):new+=L;continue
        merges+=len(L)-K;ty[(len(L),K)]+=1
        for p in range(K):
            Y=tuple((i,v//abs(v))for i,v in sorted(X.items())if abs(v)>p)
            m=Y[0][1]
            Z=[None]*3;Z[b],Z[c]=U,V;Z[a]=tuple((i,v*m)for i,v in Y)
            new.append((m,tuple(Z)))
    return new,merges,{str(t):x for t,x in ty.items()}

def main():
 a=argparse.ArgumentParser()
 a.add_argument('source');a.add_argument('--out')
 q=a.parse_args()
 with gzip.open(q.source,'rt')as f:n,T=read(f)
 R=len(T)
 stats=[]
 for r in range(30):
  old=len(T)
  for a in range(3):
   T,k,z=merges(T,a)
   stats.append(dict(pass_id=r,free=a,savings=k,types=z))
  if len(T)==old:break
 G=[Counter(C[a]for _,C in T)for a in range(3)]
 print(json.dumps(dict(n=n,start=R,found=len(T),stats=stats,single_counts=[dict(Counter(g.values()))for g in G])),flush=True)
 if q.out:
   with open(q.out,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as f:
    f.write(f'FMMQ1 {n} {n} {n} {len(T)}\n'.encode())
    for s,U in T:
     z=[s,1]
     for Z in U:z.extend([len(Z),*[q for p in Z for q in p]])
     f.write((' '.join(map(str,z))+'\n').encode())
if __name__=='__main__':main()
