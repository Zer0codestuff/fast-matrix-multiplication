"""Compact pure-integer Paley subgroup instances for odd-prime characteristic selectors."""
from pathlib import Path
from itertools import combinations,product
from collections import defaultdict,Counter
from fractions import Fraction as Q
from math import gcd,isqrt
import hashlib,json,sys
P=Path(__file__).parent

def prime(q):return q>1 and all(q%i for i in range(2,isqrt(q)+1))
def hadamard(q):
 assert prime(q) and q%4==3;M=q+1
 sq={i*i%q for i in range(1,q)}
 def chi(x):return 0 if x%q==0 else (1 if x%q in sq else -1)
 H=[[1]*M]+[[1]+[chi(i-j)-int(i==j)for j in range(q)]for i in range(q)]
 assert all(sum(x*y for x,y in zip(H[i],H[j]))==M*int(i==j)for i,j in product(range(M),repeat=2))
 return H

def rank_extend(B,x):
 y=x
 while y:
  k=y.bit_length()-1
  if k not in B:B[k]=y;break
  y^=B[k]

def find_partition(bits,p):
 m=len(bits);assert m%p==0
 # Only m=12,p=3 runs complete lexicographic partition enumeration here. Larger designs use a fixed partition.
 if (m,p)!=(12,3):return [list(range(i,i+p))for i in range(0,m,p)],None
 best=[m+1,None];ct=0
 def search(left,groups,B):
  nonlocal ct
  if not left:
   ct+=1
   if len(B)<best[0]:best[:]=[len(B),[list(z)for z in groups]]
   return
  i,*S=left
  for C in combinations(S,p-1):
   r=dict(B)
   for j in C:rank_extend(r,bits[i]^bits[j])
   search([j for j in S if j not in C],groups+[(i,*C)],r)
 search(list(range(m)),[],{});return best[1],ct

def lattice(pr,M):
 G=[[int(i==j)for j in range(M)]for i in range(M)];V=[[Q(int(i==j))for j in range(M)]for i in range(M)];changes=[]
 for rid,u in enumerate(pr):
  f=[sum(u[i]*G[i][j]for i in range(M))%4 for j in range(M)]
  if not any(f):continue
  q=4 if any(x%2 for x in f)else 2
  if q==2:f=[x//2 for x in f]
  i=next(i for i,x in enumerate(f)if x%2);v=pow(f[i],-1,q);a=[(-x*v)%q for x in f];changes.append((rid,q,i,a))
  g=[r[i]for r in G]
  for x,r in enumerate(G):
   for j in range(M):
    if i!=j:r[j]+=a[j]*g[x]
   r[i]*=q
  V[i]=[(V[i][x]-sum(a[j]*V[j][x]for j in range(M)if i!=j))/q for x in range(M)]
 assert all(sum(G[i][k]*V[k][j]for k in range(M))==int(i==j)for i,j in product(range(M),repeat=2))
 return G,V,changes

def build(q,p):
 H=hadamard(q);m=q+1;assert m%p==0 and m%8==4
 bits=[sum(1<<i for i in range(m)if H[i][j]<0)for j in range(m)]
 assert not any(x&1 for x in bits);partition,tested=find_partition(bits,p);r={}
 for v in partition:
  for j in v[1:]:rank_extend(r,bits[j]^bits[v[0]])
 S=[0]
 for u in r.values():S+=[x^u for x in S]
 # This compact builder is only for the small certified instance, not the general exponential explicitly expanded family.
 assert len(S)<=512,(m,len(S));B=sorted({tuple(sorted(x^u for x in bits)) for u in S});n=len(B)
 R=sorted({x for C in B for x in C});V=[[1-2*(x>>i&1)for i in range(m)]for x in R];D={z:i for i,z in enumerate(R)}
 inc=[[]for _ in V]
 for j,C in enumerate(B):
  for x in C:inc[D[x]].append(j)
 assert all(len(y)%p==0 for y in inc) and n%p!=0
 K=[]
 for i,L in enumerate(inc):
  K.extend([i,L[j:j+p]]for j in range(0,len(L),p))
 assert len(K)*p==n*m
 # A lattice removing all factors of 2 from the projector denominators for m=4 (mod 8).
 assert all(sum(x*y for x,y in zip(u,v))%4==0 for u,v in combinations(V,2))
 G,I,steps=lattice(V,m);X=[];Y=[]
 for u in V:
  x=[sum(I[i][j]*u[j]for j in range(m))for i in range(m)];y=[Q(sum(u[i]*G[i][j]for i in range(m)),4)for j in range(m)]
  assert all(t.denominator==1 for t in x+y);X.append(list(map(int,x)));Y.append(list(map(int,y)))
 for C in B:
  z=[D[x]for x in C];assert all(sum(X[r][i]*Y[r][j]for r in z)==(m//4)*int(i==j)for i,j in product(range(m),repeat=2))
 return dict(prime=p,paley_q=q,m=m,n=n,calls=len(K),contracted_leaf_width=p,subgroup_dimension=len(r),partitions_checked=tested,used_rays=len(R),projector_denominator=m//4,partition=partition,contexts=[[D[x]for x in C]for C in B],calls_by_ray_and_context=K,out=X,in_=Y,lattice=G,lattice_steps=steps,rays=V)
if __name__=='__main__':print(json.dumps(build(*map(int,sys.argv[1:])),indent=2))
