"""A2089: terminate the most promising deferred exact binary rigid-line
projection banks with a triangle/rank-defect feasibility solver."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product
import argparse,json,subprocess,time
from fmm_a2027_KW_nonuniform_sections import restr,dyad,nullspace,components,runs,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2062_KW_arbitrary_rigid_line_free_bank import admissible
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--limit',type=int,default=350)
 P.add_argument('--output',default='FMM-A2089-KW-deferred-rigid-banks-result.json')
 Q=P.parse_args();t0=time.monotonic();R=[];best=154
 Z=json.load(open('FMM-A2062-KW-arbitrary-rigid-line-free-bank-result.json'))['rows']
 D={}
 for p,F in runs():D[p]=F
 E={}
 # Prefer the source where 154 was actually reached, then the best
 # weight-only floor across remaining independent rectangular archives.
 order=sorted([z for z in Z if z.get('scope')=='deferred'],key=lambda z:('19.txt'not in z['source'],z['lower'],z['n']))
 for o in order:
  if len(R)>=Q.limit or time.monotonic()-t0>=Q.seconds:break
  p,h,u=o['source'],o['axis'],o['line'];g=3-h
  F=D[p];T=list(restr(F,u,h));N=len(T);D0=[dyad(t[0],t[h])for t in T];L=nullspace(D0);C=components(L,T)
  V=sorted(C,key=lambda p:len(p[1]));bounds=[len(I)-admissible(I,K,T,g)for I,K in V]
  seen=set(i for I,K in V for i in I)
  fixed=sum(bool(t[g])for i,t in enumerate(T)if i not in seen)
  proof='candidate';L0=[]
  for j,(I,K)in enumerate(V):
   if fixed+sum(bounds)>=best:
    proof='global bound';break
   x=solve(I,K,T,g,limit=3000)
   if x:
    bounds[j]=len(I)-x['removed'];L0.append(x);continue
   n=len(I);d=len(K)
   if d>=32:proof='deferred';break
   q={i:sum((l>>i&1)<<j for j,l in enumerate(K))for i in I}
   H=Counter((q[i],T[i][g])for i in I)
   to=n-(best-1-fixed-sum(bounds)+bounds[j])
   if to>n:proof='global bound';break
   if to<0:to=0
   raw=(len(H),to,10000,150,*(v for (k,y),w in H.items()for v in (k,y,w)))
   P0=subprocess.run(['./fmm_a2044_KW_weighted_rank_defect'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
   head,*ans=P0.stdout.splitlines();info=list(map(int,head.split()));L0.append([n,d,to,info])
   if info[0]==0:proof='global bound';break
   if info[0]==1:proof='deferred';break
   Y=[tuple(map(int,x.split()))for x in ans];M,fail=analyze(Y,list(range(len(Y))));assert not fail
   for i in I:
    x=q[i];y=T[i][g]
    for j in sorted(M,reverse=True):
     if x>>j&1:a0,b0,_=M[j];x^=a0;y^=b0
    T[i][g]=y
   # A feasible allocation is an upper bound; retain the proved lower bound.
  S=[t for t in T if all(t)];r=len(S)
  if r<best:
   assert tensor(S,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
   best=r;proof='verified';print('VERIFIED',r,p,h,u,flush=True)
   with Path(f'FMM-A2089-KW-deferred-rigid-r{r}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {r}\n')
    for x,y,z0 in S:
     z=sum((z0>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
     file.write(' '.join(map(str,(x,y,z)))+'\n')
  R.append(dict(source=p,axis=h,line=u,proof=proof,remaining_form=r,local=L0))
 H=Counter(r['proof']for r in R);print('best',best,H,'elapsed',time.monotonic()-t0,flush=True)
 with Path(Q.output).open('x')as file:json.dump(dict(best=best,rows=R,tally=H),file,indent=2)
if __name__=='__main__':main()
