"""A2094: exact weight among sums of native +1 star patches; no greedy
projection that would lose cancellations at shared new or old rays."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,json,time
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,mat_rank,factor
from fmm_a2018_KW25_binary_full_shell import tensor

def patch(B,u):
 i,j,k=u;M,N,P=B[i][1],B[j][1],B[k][1];a,b,c=B[i][0],B[j][0],B[k][0]
 return {a:M,b:N,c:M^N,a^c:M,b^c:N}
def add(V,W):
 A=V.copy()
 for x,y in W.items():A[x]=A.get(x,0)^y
 return {x:y for x,y in A.items()if y}
def delta(V,M,R):
 return sum(mat_rank(M.get(x,0)^y)-R.get(x,0)for x,y in V.items())
def make(U,M,N,h):
 a,b=(h+1)%3,(h+2)%3;T=[]
 for f,v in add(M,U).items():
  for x,y in factor(v):
   z=[0,0,0];z[h]=f;z[a]=x;z[b]=y;T.append(z)
 return T
def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--output',default='FMM-A2094-KW-star-patch-synergy-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F))
 O=json.load(open('FMM-A2092-KW-shared-hub-two-new-rays-result.json'));R=[];t0=time.monotonic();found=0;best=153
 ref={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
 for h in range(3):
  B=grouped(F,h);M={a:b for a,b,I in B};N={a:len(I)for a,b,I in B}
  H={};J=[];C=Counter();seen=set()
  for o in O['rows'][h]['seeds']:
   v=patch(B,o['groups']);t=tuple(sorted(v.items()))
   if t in H:continue
   H[t]=len(J);J.append((v,o))
  L=defaultdict(list)
  for i,(V,o)in enumerate(J):
   for j in V:L[j].append(i)
  for ii in L.values():
   for i,j in combinations(ii,2):seen.add((i,j))
  F0=[]
  def save(V,kind,ids,d):
   nonlocal found,best
   r=153+d
   if d<=0:
    T=make(V,M,N,h)
    assert r==len(T)and tensor(T)==ref
    if (r<best or found<16):
     best=min(best,r);p0=Path(f'FMM-A2094-KW-star-patch-r{r}-verified-F2-{found}.txt')
     with p0.open('x')as file:
      file.write(f'6 6 6 {r}\n')
      for z in T:file.write(' '.join(map(str,z))+'\n')
     print('VERIFIED',r,h,ids,p0.name,flush=True)
     found+=1
    F0.append(dict(n=r,steps=[J[k][1]for k in ids],type=kind))
  P0=[]
  for i,j in sorted(seen):
   V=add(J[i][0],J[j][0]);d=delta(V,M,N);C[2,d]+=1
   if not V:continue
   if d<=1:P0.append((V,i,j,d))
   if d<=0:save(V,2,[i,j],d)
  print('axis',h,'atomic',len(J),'pairs',len(seen),'short outcomes',len(P0),C,flush=True)
  W=set()
  for V,i,j,d in P0:
   if time.monotonic()-t0>=Q.seconds:break
   S=set(k for f in V for k in L[f])
   for k in sorted(S-set([i,j])):
    z=tuple(sorted((i,j,k)))
    if z in W:continue
    W.add(z)
    U=add(V,J[k][0]);dd=delta(U,M,N);C[3,dd]+=1
    if U and dd<=0:save(U,3,list(z),dd)
   if best<153:break
  print('axis',h,C,flush=True)
  R.append(dict(axis=h,counts=[[list(k),v]for k,v in sorted(C.items())],neutral=F0))
  if best<153:break
 with Path(Q.output).open('x')as file:json.dump(dict(source=p,best=best,rows=R),file,indent=2)
if __name__=='__main__':main()
