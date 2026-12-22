"""A2084: secondary dense control, nonuniform 556->555 exact bank optimum."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def enc(v):return sum((int(x)%2)<<j for j,x in enumerate(v))
def retract(F,h,u):
 p=(u&-u).bit_length()-1;J=[j for j in range(6)if j!=p];g=3-h
 def row(x,rigid):
  if rigid and x>>p&1:x^=u
  return sum((x>>j&1)<<i for i,j in enumerate(J))
 V=[]
 for U,B,C in F:
  A=enc(U)
  X=sum(row(enc(B[6*i:6*i+6]),h==1)<<(5*i)for i in range(5))
  Y=sum(row(enc(C[6*i:6*i+6]),h==2)<<(5*i)for i in range(5))
  T=[A,X,Y]
  if T[h]and A:V.append(T)
 return V
def main():
 P='FMM-A2084-Lille-5x5x6-LRP.bz2';F,ori,sha=data(P,(5,5,6));R=[];best=999
 for h in (1,2):
  g=3-h
  for u in range(1,64):
   T=retract(F,h,u);N=len(T);D=[dyad(t[0],t[h])for t in T];L=nullspace(D);C=components(L,T)
   r=[solve(I,K,T,g,limit=250000)for I,K in C]
   if any(x is None for x in r):
    R.append(dict(h=h,u=u,n=N,lower=N-sum(len(I)for I,K in C),status='deferred'));continue
   T=[x for x in T if all(x)];rr=len(T)
   assert tensor(T,5,5,5)=={(5*i+j,5*j+k):1<<(5*i+k)for i,j,k in product(range(5),repeat=3)}
   R.append(dict(h=h,u=u,n=N,bankrank=N-len(L),optimal=rr,cert=r))
   if rr<best:
    best=rr
    print('best',rr,h,u,flush=True)
    with Path(f'FMM-A2084-KW-555-free-bank-r{rr}-verified-F2.txt').open('x')as file:
     file.write(f'5 5 5 {rr}\n')
     for x,y,z0 in T:
      z=sum((z0>>(5*i+j)&1)<<(5*j+i)for i,j in product(range(5),repeat=2))
      file.write(' '.join(map(str,(x,y,z)))+'\n')
 print('best finished',best,'covered',sum(x.get('status')!='deferred'for x in R),flush=True)
 with Path('FMM-A2084-KW-556-to-555-free-bank-result.json').open('x')as file:json.dump(dict(source=P,sha=sha,best=best,rows=R),file,indent=2)
if __name__=='__main__':main()
