"""A2070: fixed slice rays, two general matrix corrections. Paired and
balanced triple rank inequalities, followed by exact constructive pilots."""
from pathlib import Path
from itertools import combinations,product
from collections import defaultdict,Counter
import argparse,json,time,functools,random
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2027_KW_nonuniform_sections import dyad,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank

def grouped(F,h):
 a,b=(h+1)%3,(h+2)%3;B=defaultdict(list)
 for i,t in enumerate(F):B[t[h]].append(i)
 X=[]
 for x,I in B.items():
  y=0
  for i in I:y^=dyad(F[i][a],F[i][b])
  X.append((x,y,I))
 return X

def mat_rank(v):
 D={};k=(1<<36)-1
 while v:
  i=(v.bit_length()-1)//36
  z=(v>>(36*i))&k
  v^=z<<(36*i)
  while z:
   j=z.bit_length()-1
   if j not in D:D[j]=z;break
   z^=D[j]
 return len(D)

def circuits(A):
 P=defaultdict(list);Q=set();I={v:i for i,v in enumerate(A)}
 for i,j in combinations(range(len(A)),2):
  x=A[i]^A[j];m=(1<<i)^(1<<j)
  if x in I:Q.add(m^(1<<I[x]))
  for n in P[x]:
   if (m^n).bit_count()==4:Q.add(m^n)
  P[x].append(m)
 return sorted(Q)

def modes(D):
 G=defaultdict(list);C=set()
 for x in D:
  for i in inds(x):G[i].append(x)
 for V in G.values():
  for x,y in combinations(V,2):
   z=x^y
   if x&z and y&z:
    ids=tuple(sorted((x,y,z)))
    C.add(ids)
 return sorted(C,key=lambda q:((q[0]|q[1]).bit_count(),q))

def lower(M,types):
 n=len(M);D=[0]*(1<<n);Z=[0]*(1<<n)
 for i in range(1,1<<n):
  u=i&-i;j=u.bit_length()-1
  D[i]=D[i^u]^M[j];Z[i]=Z[i^u]^types[j]
 @functools.lru_cache(None)
 def coeffcost(S):
  if not S:return 0
  z=S&-S
  value=coeffcost(S^z)
  t=S
  while t:
   if t&z and not Z[t]:
    value=max(value,mat_rank(D[t])+coeffcost(S^t))
   t=(t-1)&S
  return value
 return coeffcost((1<<n)-1)

def seek(M,C,orig,depth=1):
 cache={}
 def R(v):
  if v not in cache:cache[v]=mat_rank(v)
  return cache[v]
 U=list(set([0]+M+[x^y for x,y in combinations(M,2)]))
 # Individual M_u and two-bank sums are sufficient for this first
 # constructive pilot; no impossibility claim is drawn from misses.
 for x in U:
  a=sum(R(m^x)for m,c in zip(M,C)if c==1)
  if a>=orig:continue
  for y in U:
   b=sum(R(m^(y if c==2 else x^y))for m,c in zip(M,C)if c!=1)
   if a+b<orig:return x,y,a+b

def factor(V):
 P={};U=[]
 for i in range(36):
  x=(V>>(36*i))&((1<<36)-1)
  while x:
   j=x.bit_length()-1
   if j not in P:P[j]=x,1<<len(U);U.append((V>>(36*i))&((1<<36)-1));break
   y,c=P[j];x^=y
 E=[0]*len(U)
 for i in range(36):
  x=(V>>(36*i))&((1<<36)-1);q=0
  while x:
   j=x.bit_length()-1;y,c=P[j];x^=y;q^=c
  # Each echelon row's payload must expand into selected original rows.
  # Recompute using a separately derived basis to avoid mistaking echelon
  # rows for original rows.
 B={}
 for i,x in enumerate(U):
  t=1<<i
  while x:
   j=x.bit_length()-1
   if j not in B:B[j]=x,t;break
   y,c=B[j];x^=y;t^=c
 for i in range(36):
  x=(V>>(36*i))&((1<<36)-1);q=0
  while x:
   j=x.bit_length()-1;y,c=B[j];x^=y;q^=c
  for j in inds(q):E[j]|=1<<i
 return list(zip(E,U))

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--max-width',type=int,default=7)
 P.add_argument('--output',default='FMM-A2070-KW-two-relation-balanced-rank-sieve-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F));t0=time.monotonic();Z=[]
 ref={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;X=grouped(F,h);D=circuits([t[0]for t in X]);P0=modes(D);c=Counter();L=[]
  print('axis',h,'rays',len(X),'circuits',len(D),'planes',len(P0),flush=True)
  for trio in P0:
   x,y,z=trio;I=list(inds(x|y))
   if len(I)>Q.max_width:break
   if time.monotonic()-t0>=Q.seconds:break
   S=[X[i]for i in I]
   M=[u for v,u,j in S];types=[(x>>i&1)|((y>>i&1)<<1)for i in I]
   rr=sum(len(j)for v,u,j in S);lb=lower(M,types)
   assert all(mat_rank(u)==len(j)for v,u,j in S) and lb<=rr
   c[len(I),'closed' if lb==rr else'open']+=1
   if lb==rr:continue
   L.append(dict(group_ids=I,indices=[j for v,u,j in S],type=types,r=rr,lower=lb))
   ans=seek(M,types,rr)
   if ans is None:continue
   x,y,r=ans
   G=[t for i,t in enumerate(F)if i not in set(j for v,u,I0 in S for j in I0)]
   for typ,(f,m,_)in zip(types,S):
    z=m^(x if typ&1 else 0)^(y if typ&2 else 0)
    for u,v in factor(z):
     t=[0,0,0];t[h]=f;t[a]=u;t[b]=v;G.append(t)
   assert len(G)<=152 and tensor(G,6,6,6)==ref
   with Path(f'FMM-A2070-KW-two-relation-r{len(G)}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {len(G)}\n')
    for t in G:file.write(' '.join(map(str,t))+'\n')
   print('VERIFIED',len(G),h,I,types,flush=True)
   c['found']+=1;break
  q=dict(axis=h,n=len(X),circuits=len(D),planes=len(P0),counts=[[list(k)if isinstance(k,tuple)else k,v]for k,v in c.items()],remaining=L)
  Z.append(q);print(h,c,flush=True)
  if c['found']:break
 with Path(Q.output).open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
