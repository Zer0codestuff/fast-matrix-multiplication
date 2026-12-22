"""A2046: full matched binary hyperplane projections of Lille/Perminov 677."""
from pathlib import Path
from itertools import product
import json,subprocess
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2045_KW_double_kernel_668 import opt,enc
from fmm_a2027_KW_nonuniform_sections import tensor

def maps(u,v):
 p=(u&-u).bit_length()-1;J=[i for i in range(7)if i!=p]
 def L(a):
  if a>>p&1:a^=u
  return sum((a>>j&1)<<i for i,j in enumerate(J))
 E=[None]*6
 for x in range(128):
  if (x&v).bit_count()%2:continue
  t=L(x)
  if t and t.bit_count()==1:E[t.bit_length()-1]=x
 assert all(E)
 return [sum((L(1<<j)>>i&1)<<j for j in range(7))for i in range(6)],E

def retract(F,p,v,u,q):
 L,E=maps(p,v);R,J=maps(u,q)
 def row(x,K):return sum(((x&w).bit_count()%2)<<j for j,w in enumerate(K))
 S=[]
 for A,B,C in F:
  X=sum(row(enc(A[7*i:7*(i+1)]),L)<<(6*i)for i in range(6))
  Z=sum(row(enc(C[7*i:7*(i+1)]),J)<<(6*i)for i in range(6))
  vals=[row(enc(B[7*i:7*(i+1)]),R)for i in range(7)]
  Y=0
  for i,t in enumerate(E):
   f=0
   for j in range(7):
    if t>>j&1:f^=vals[j]
   Y|=f<<(6*i)
  if X and Y and Z:S.append([X,Y,Z])
 return S

def main():
 P='FMM-A2045-Lille-6x7x7-LRP.bz2';F,o,sha=data(P,(6,7,7))
 s=' '.join(map(str,(len(F),*(enc(t[h][7*i:7*(i+1)])for t in F for h in (0,1,2)for i in range((6,7,6)[h])))))+'\n'
 Z=subprocess.run(['./fmm_a2046_KW_double_dimension_677'],input=s,text=True,capture_output=True,check=True)
 head,*O=Z.stdout.splitlines();S=[];best=999
 print('top',head,O[:5],flush=True)
 for z in O:
  n,p,v,u,q=map(int,z.split());G=retract(F,p,v,u,q);assert len(G)==n
  J=[]
  for h in range(3):
   T,C=opt([t.copy()for t in G],h)
   if T is None:
    J.append(dict(axis=h,scope='deferred'));continue
   r=len(T);J.append(dict(axis=h,rank=r,components=C));assert tensor(T,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
   if r<best:
    best=r
    print('best',r,n,(p,v,u,q),h,flush=True)
    with Path(f'FMM-A2046-677-r{r}-verified-F2.txt').open('x')as file:
     file.write(f'6 6 6 {r}\n')
     for x,y,z0 in T:
      z=sum((z0>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
      file.write(' '.join(map(str,(x,y,z)))+'\n')
  S.append(dict(n=n,parameters=[p,v,u,q],reencode=J))
 R=dict(source=P,sha=sha,raw_census=list(map(int,head.split())),best_optimized=best,charts=S)
 with Path('FMM-A2046-677-double-binary-projection-frontier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
