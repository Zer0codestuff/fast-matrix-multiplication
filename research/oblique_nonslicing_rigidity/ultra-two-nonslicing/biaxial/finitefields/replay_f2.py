"""Independent Python integers, high-pivot elimination of every exported F2 witness."""
from pathlib import Path
from itertools import product
from math import gcd
import json,sys
P=Path(__file__).parent
U=(1<<64)-1

def witnesses(seed):
 def rnd():
  nonlocal seed
  seed=(seed+0x9e3779b97f4a7c15)&U;x=seed
  x=((x^(x>>30))*0xbf58476d1ce4e5b9)&U;x=((x^(x>>27))*0x94d049bb133111eb)&U
  return x^(x>>31)
 def sub(m,a):
  basis={};out=[]
  while len(out)<a:
   x=t=rnd()&((1<<m)-1)
   while t:
    v=t&-t
    if v in basis:t^=basis[v]
    else:basis[v]=t;out.append(x);break
  return out
 return sub

def check(params,seed):
 m,p,a,c,L=params;sub=witnesses(seed);B={};total=0
 for _ in range(L):
  X,Y=sub(m,a),sub(p,c)
  for x in X:
   S=[]
   while x:
    b=x&-x;S.append((b.bit_length()-1)*p);x^=b
   for y in Y:
    total+=1;z=sum(y<<s for s in S)
    while z:
     h=z.bit_length()-1
     if h in B:z^=B[h]
     else:B[h]=z;break
 return len(B),total

def core_set(N):
 S=set()
 for m,p in product(range(2,N+1),repeat=2):
  for a,c in product(range(1,1+m//2),range(1,1+p//2)):
   u,v=gcd(m,a),gcd(p,c);ar=m*p;leaf=a*c;z=min((m//u,p//v,a//u,c//v),(p//v,m//u,c//v,a//u))
   S.update(z+(q,) for q in {ar//leaf,(ar+leaf-1)//leaf})
 return S

if __name__=='__main__':
 n=int(sys.argv[1]) if len(sys.argv)>1 else 25
 data={}
 for f in ('f2_scout.tsv','f2_deep.tsv'):
  for l in (P/f).read_text().splitlines():
   row=list(map(int,l.split()));rank,target,seed=row[5:];assert target==min(row[0]*row[1],row[2]*row[3]*row[4])
   if rank==target:data[tuple(row[:5])]=seed
 targets=core_set(n);assert targets<=set(data);exam=subs=0
 for row in sorted(targets):
  rank,used=check(row,data[row]);assert rank==min(row[0]*row[1],row[2]*row[3]*row[4]),(row,data[row],rank)
  subs+=used;exam+=rank
 print(json.dumps(dict(bound=n,normalized_cores=len(targets),component_product_vectors=subs,rank_sum=exam,violations=0,mode='independent Python high-pivot exact F2 replay'),indent=2))
