"""A2062: all 127 binary rigid lines on both 667 incident sides, even
lines not killing any original rank-one physical coefficient matrix."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import argparse,json,subprocess
from fmm_a2027_KW_nonuniform_sections import restr,dyad,nullspace,components,runs,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze

def admissible(I,K,T,h):
 V=defaultdict(Counter)
 for i in I:
  x=sum((k>>i&1)<<j for j,k in enumerate(K))
  V[x][T[i][h]]+=1
 return sum(max(L.values())for L in V.values())

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--initial',type=int,default=154)
 P.add_argument('--output',default='FMM-A2062-KW-arbitrary-rigid-line-free-bank-result.json')
 Q=P.parse_args();R=[];O=[];best=Q.initial
 for p,F in runs():
  H=Counter()
  for h in (1,2):
   g=3-h
   for u in range(1,128):
    H['tested']+=1
    T=list(restr(F,u,h));N=len(T);D=[dyad(t[0],t[h])for t in T];L=nullspace(D)
    U=components(L,T);forced=N-sum(len(I)for I,K in U)
    forced-=sum(not T[i][g]for i in set(range(N))-set(i for V,K in U for i in V))
    if forced>=best:
     H['forced bound']+=1;continue
    M=sum(admissible(I,K,T,g)for I,K in U)
    t0=sum(not T[i][g]for i in set(range(N))-set(i for V,K in U for i in V))
    if N-t0-M>=best:
     H['cohort bound']+=1;continue
    cert=[];deferred=False
    for I,K in U:
     r=solve(I,K,T,g,limit=500000)
     if r is None:deferred=True;break
     cert.append(r)
    if deferred:
     H['deferred large bank']+=1;R.append(dict(source=p,axis=h,line=u,n=N,lower=N-t0-M,scope='deferred'));continue
    V=[t for t in T if all(t)];r=len(V)
    R.append(dict(source=p,axis=h,line=u,n=N,optimal=r,cert=cert));H['full exact bank optimum']+=1
    if r<best:
     best=r
     assert tensor(V,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
     print('VERIFIED',r,p,h,u,flush=True)
     with Path(f'FMM-A2062-KW-arbitrary-rigid-line-r{r}-verified-F2.txt').open('x')as file:
      file.write(f'6 6 6 {r}\n')
      for x,y,z0 in V:
       z=sum((z0>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
       file.write(' '.join(map(str,(x,y,z)))+'\n')
  print(p,H,flush=True);O.append(dict(source=p,counts=H))
 with Path(Q.output).open('x')as file:json.dump(dict(best=best,rows=R,coverage=O),file,indent=2)
if __name__=='__main__':main()
