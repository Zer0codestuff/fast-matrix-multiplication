#!/usr/bin/env python3
"""Exact reconstruction from only four slices, with codimension near n/2."""
from transverse import *
import random
def diag(c):return [[x*(i==j)for j in range(len(c))]for i,x in enumerate(c)]
def section(a,n):return [r[:n]for r in a[:n]]
def make(n,k,seed):
 r=n+k;rng=random.Random(seed)
 H=I(r)
 for _ in range(12*r):
  i,j=rng.sample(range(r),2);c=rng.choice((-1,1))
  H[i]=[x+c*y for x,y in zip(H[i],H[j])]
 G=inv(H);assert G is not None
 eig=[list(range(r))]+[rng.sample(range(-3*r,3*r),r)for _ in range(2)]
 F=[mm(mm(H,diag(e)),G)for e in eig]
 return [section(z,n)for z in F],eig
def verify(A,eig,R,n,k):
 r=n+k;Z=R["extension"];D=I(r);rest=[I(n)]+A;qs=[];count=0
 for h,v in enumerate(eig[0]):
  P=I(r)
  for j,w in enumerate(eig[0]):
   if j!=h:P=[[x/(v-w)for x in row]for row in mm(P,sub(Z[0],diag([w]*r)))]
  assert rank(P)==1 and mm(P,P)==P
  for j in range(3):assert mm(Z[j],P)==[[eig[j][h]*x for x in row]for row in P]
  P0=section(P,n);assert rank(P0)==1
  i,j=next((x,y)for x,y in itertools.product(range(n),repeat=2)if P0[x][y])
  b=[v[j]for v in P0];c=[x/P0[i][j] for x in P0[i]]
  a=[1]+[z[h]for z in eig]
  qs.append((a,b,c))
 for i,j,p in itertools.product(range(4),range(n),range(n)):
  assert sum(a[i]*b[j]*c[p]for a,b,c in qs)==rest[i][j][p]
  count+=1
 return count,qs
def main():
 found=[]
 for n,k in [(5,2),(7,3),(8,3),(9,4),(11,5),(13,6)]:
  for seed in range(931,971):
   A,eig=make(n,k,seed);z=analysis(A,k,True,True)
   if z["status"]=="unique commuting extension":break
  assert z["status"]=="unique commuting extension"
  old=analysis(A,k)
  assert old["status"]=="not transverse: intersection dimension" and n<3*k
  count,qs=verify(A,eig,z,n,k)
  found.append({"n":n,"k":k,"rank":n+k,"seed":seed,"without_pencils":old["dims"],"with_pencils":z["dims"],"maximal_pencil_commutators":len(z["pencil_ranks"]),"verified_tensor_coefficients":count})
 print(json.dumps(found,indent=2))
if __name__=="__main__":main()
