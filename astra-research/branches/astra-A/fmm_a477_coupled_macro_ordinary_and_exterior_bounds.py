"""Check local shared-output contractions, whose Koszul rank is multiplied by four in T tensor D4."""
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
import argparse,json,math,random

def ix(x):
 while x:
  low=x&-x;yield low.bit_length()-1;x^=low

def rank(R):
 P={}
 for x in R:
  while x:
   i=x.bit_length()-1
   if i not in P:P[i]=x;break
   x^=P[i]
 return len(P)

def xor(xs):
 x=0
 for y in xs:x^=y
 return x

@lru_cache(None)
def wedge(c,p):
 L=[sum(1<<i for i in v)for v in combinations(range(c),p)];R=[sum(1<<i for i in v)for v in combinations(range(c),p+1)];d={x:i for i,x in enumerate(R)}
 return L,R,[[d.get(v|(1<<j),-1)if not(v>>j&1)else -1 for j in range(c)]for v in L]

def koszul(U,V,W,a,c,b,p):
 L,R,A=wedge(c,p);M=[0]*(len(R)*b)
 for x,y,z in zip(U,V,W):
  for i,t in enumerate(A):
   for j in ix(y):
    s=t[j]
    if s>=0:
     for m in ix(z):M[s*b+m]^=x<<(i*a)
 return rank(M)

def grasm(d,c,rr):
 if c==d:return [tuple(1<<j for j in range(d))]
 if d<=5:
  H=set()
  for I in combinations(range(d),c):
   J=[j for j in range(d)if j not in I];Z=[(i,j)for i,x in enumerate(I)for j in J if j<x]
   for M in range(1<<len(Z)):
    C=[1<<i for i in I]
    for e in ix(M):i,j=Z[e];C[i]^=1<<j
    H.add(tuple(C))
  return sorted(H)
 H=set()
 while len(H)<80:
  Y=tuple(rr.sample(range(1,1<<d),c))
  if rank(Y)==c:H.add(Y)
 return sorted(H)

def col(V,I):return [sum(((v&t).bit_count()%2)<<j for j,t in enumerate(I))for v in V]

def mul(A,B):return [xor(A[i]for i in ix(x))for x in B]

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--max-packets',type=int,default=325);a=p.parse_args();d=json.loads(a.source.read_bytes());R=[];rr=random.Random(477)
 for z in d['samples'][:a.max_packets]:
  u,v,w=z['UWV'];a0,d0,b0=z['modal_ranks'];n=z['term_count'];best=z['flattening_lower'];rec=None
  if a0==b0:
   M=[tuple(xor(W for U,V,W in zip(u,v,w)if U>>j&1 and ((V&t).bit_count()%2))for j in range(a0))for t in range(1,1<<d0)];inv0=[m for m in M if rank(m)==a0]
   for base in inv0[:6]:
    H={xor(base[i]for i in ix(k)):k for k in range(1<<a0)};I=[H[1<<i]for i in range(a0)];N=[mul(I,m)for m in M];Q=min(len(N),63)
    for i,j in combinations(range(Q),2):
     A=mul(N[i],N[j]);B=mul(N[j],N[i]);r=rank([x^y for x,y in zip(A,B)]);b=4*a0+2*r
     if b>best:best=b;rec=dict(kind='commutator',base=M.index(base)+1,left=i+1,right=j+1,rank=r)
     if best>=4*n:break
    if best>=4*n:break
  if best<4*n:
   groups=[(c,grasm(d0,c,rr))for c in sorted(set([min(3,d0),min(5,d0),d0]))if c>=2];
   for c,Is in groups:
    for I in Is:
     V=col(v,I)
     for p0 in sorted(set([1,c//2,c-2])):
      if not 0<p0<c-1:continue
      k0=koszul(u,V,w,a0,c,b0,p0);den=math.comb(c-1,p0);b=(4*k0+den-1)//den
      if b>best:best=b;rec=dict(kind='koszul',projection=I,exterior=p0,rank=k0,scale=den)
      if best>=4*n:break
     if best>=4*n:break
    if best>=4*n:break
  R.append(dict(slots=z['slots'],n=n,shape=z['modal_ranks'],certified=best,closed=best==4*n,certificate=rec));assert best<=4*n
 from collections import Counter
 S=Counter((x['n'],tuple(x['shape']),x['closed'])for x in R);print('closed',sum(z['closed']for z in R),'total',len(R),'4-slot',[(k,v)for k,v in S.items()if k[0]==4],flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),results=R,counts=[[*k,v]for k,v in S.items()],scope='Binary exact ordinary flattening; or take a shared linear output compression with identical action on three private copies and hence on the fourth, making Koszul block diagonal as four identical matrices. Commutator uses identical invertible/normalizing slices in all four copies. Scoped to selected A475 packets.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
