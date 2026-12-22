"""A2045: full binary codimension-two projection census of Lille 668/203."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,subprocess
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2017_KW25_binary_pin_frontier import basis,rem

def maps(u,v):
 D=basis(u);i0={i for i,w in D};J=[i for i in range(8)if i not in i0]
 def L(a):
  x=rem(a,D);return sum((x>>i&1)<<j for j,i in enumerate(J))
 E=[None]*6
 for x in range(256):
  if any((w&x).bit_count()%2 for w in v):continue
  t=L(x)
  if t and t.bit_count()==1:E[t.bit_length()-1]=x
 assert all(E)
 l=[sum((L(1<<j)>>i&1)<<j for j in range(8))for i in range(6)]
 return l,E

def enc(v):return sum((int(x)%2)<<j for j,x in enumerate(v))
def retract(F,u,v):
 L,E=maps(u,v)
 def row(x,K):
  return sum(((x&w).bit_count()%2)<<j for j,w in enumerate(K))
 S=[]
 for A,B,C in F:
  f=[enc(A),sum(row(enc(B[8*i:8*(i+1)]),L)<<(6*i)for i in range(6)),
            sum(row(enc(C[8*i:8*(i+1)]),E)<<(6*i)for i in range(6))]
  if all(f):S.append(f)
 return S

def opt(T,h):
 N=len(T);a,b=(h+1)%3,(h+2)%3
 L=nullspace([dyad(t[a],t[b])for t in T]);C=components(L,T)
 E=[]
 for I,K in C:
  q=solve(I,K,T,h,limit=50000)
  if q is None:return None,None
  E.append(q)
 return [t for t in T if all(t)],E

def main():
 P='FMM-A2045-Lille-6x6x8-LRP.bz2';F,ori,sha=data(P,(6,6,8))
 s=' '.join(map(str,(len(F),*(enc(t[h][8*i:8*(i+1)])for t in F for h in (1,2)for i in range(6)))))+'\n'
 Z=subprocess.run(['./fmm_a2045_KW_double_kernel_668'],input=s,text=True,capture_output=True,check=True)
 head,*O=Z.stdout.splitlines();S=[];best=999
 print('top',head,O[:5],flush=True)
 for z in O:
  n,a,b,c,d=map(int,z.split());U=(a,b);V=(c,d);G=retract(F,U,V);assert len(G)==n
  J=[]
  for h in range(3):
   T,C=opt([t.copy()for t in G],h)
   if T is None:
    J.append(dict(axis=h,scope='deferred'));continue
   r=len(T);J.append(dict(axis=h,rank=r,components=C));assert tensor(T,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
   if r<best:
    best=r
    print('best',r,n,U,V,h,flush=True)
    with Path(f'FMM-A2045-668-r{r}-verified-F2.txt').open('x')as file:
     file.write(f'6 6 6 {r}\n')
     for x,y,z0 in T:
      z=sum((z0>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
      file.write(' '.join(map(str,(x,y,z)))+'\n')
  S.append(dict(n=n,U=U,V=V,reencode=J))
 R=dict(source=P,sha=sha,raw_census=list(map(int,head.split())),best_optimized=best,charts=S)
 with Path('FMM-A2045-668-double-binary-projection-frontier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
