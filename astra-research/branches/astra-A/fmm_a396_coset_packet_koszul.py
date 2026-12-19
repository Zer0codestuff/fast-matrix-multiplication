"""Exact GF(2) Koszul flattenings of the merged hard UV storage component."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from math import comb
import argparse,json,random,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add

def compact(X):
 B={}
 for x in X:
  h=0
  while x:
   i=(x&-x).bit_length()-1
   if i not in B:B[i]=(x,h^(1<<len(B)));break
   b,u=B[i];x^=b;h^=u
 def coords(x):
  h=0
  while x:
   b,u=B[(x&-x).bit_length()-1];x^=b;h^=u
  return h
 return len(B),[coords(x)for x in X]

def koszul(U,V,W,a,b,c,p):
 A=list(combinations(range(a),p));B={sum(1<<j for j in q):i for i,q in enumerate(combinations(range(a),p+1))};S=[0]*(len(A)*b);T=defaultdict(int)
 for x,y,z in zip(U,V,W):
  for i in pos(x):
   for j in pos(y):
    T[i,j]^=z
 for i,j in T.copy():
  if not T[i,j]:del T[i,j]
 for k,E in enumerate(A):
  mask=sum(1<<i for i in E)
  for (i,j),z in T.items():
   if not mask>>i&1:S[k*b+j]^=z<<(B[mask^(1<<i)]*c)
 D={}
 for x in sorted(S,key=int.bit_count):add(D,x,0)
 return len(D),(len(S),len(B)*c)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);p.add_argument('--trials',type=int,default=5);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=Z['baseline_terms'];X=[compact([z[i]for z in T])for i in range(3)];rng=random.Random(286721+Z['candidate']);A=[];best=0
 for j in range(3):
  k=(j+1)%3;l=(j+2)%3;aa,U=X[j];bb,V=X[k];cc,W=X[l]
  for q in sorted(set(range(3,min(aa,11)+1))|{aa}):
   for d in reversed(range(1,q-1)):
    Max0=min(comb(q,d)*bb,comb(q,d+1)*cc);dr=comb(q-1,d);UB=(Max0+dr-1)//dr
    if UB<max(15,best) or Max0>7000 or time.monotonic()-start>a.seconds:continue
    for rep in range(1 if q==aa else a.trials):
     basis=[rng.randrange(1,1<<q)for _ in range(aa)] if q<aa else [1<<i for i in range(aa)]
     B={};
     for x in basis:add(B,x,0)
     if len(B)<q:continue
     H=[]
     for u0 in U:
      x=0
      for i in pos(u0):x^=basis[i]
      H.append(x)
     r,m=koszul(H,V,W,q,bb,cc,d);lb=(r+dr-1)//dr;best=max(best,lb);e=dict(wedge_axis=j,projected=q,right_modes=(bb,cc),power=d,matrix=m,rank=r,rank_per_product=dr,lower_bound=lb,projection=basis,elapsed=time.monotonic()-start);A.append(e);print(e,flush=True)
     if lb>=Z['slots']:break
     if time.monotonic()-start>a.seconds:break
    if best>=Z['slots']:break
   if best>=Z['slots']:break
  if best>=Z['slots']:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],exact_local_lower_bound=best,slots=Z['slots'],trials=A,scope='Actual compact merged target tensor, arbitrary GF(2) wedge projections. Every recorded Koszul rank is checked by low-pivot exact matrix elimination. Bound is local rank, not limited to dictionary.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
