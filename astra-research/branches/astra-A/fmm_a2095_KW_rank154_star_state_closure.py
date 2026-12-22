"""A2095: exact attained star-patch state closure with one carried product."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter,deque
import argparse,json,time
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped
from fmm_a2018_KW25_binary_full_shell import tensor
from fmm_a2094_KW_new_ray_star_patch_synergy import patch,add,delta,make

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=75);P.add_argument('--states',type=int,default=50000)
 P.add_argument('--budget',type=int,default=1)
 P.add_argument('--output',default='FMM-A2095-KW-rank154-star-state-closure-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F))
 O=json.load(open('FMM-A2092-KW-shared-hub-two-new-rays-result.json'));R=[];t0=time.monotonic()
 ref={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
 for h in range(3):
  B=grouped(F,h);M={a:b for a,b,I in B};N={a:len(I)for a,b,I in B};D={};V=[];L=defaultdict(list)
  for o in O['rows'][h]['seeds']:
   u=patch(B,o['groups']);t=tuple(sorted(u.items()))
   if t in D:continue
   j=len(V);D[t]=j;V.append(u)
   for a in u:L[a].append(j)
  q=deque((u,[i])for i,u in enumerate(V));seen={tuple(sorted(u.items()))for u in V}
  C=Counter();count=0;ok=False;maxdepth=0
  while q and count<Q.states and time.monotonic()-t0<Q.seconds:
   u,p0=q.popleft();count+=1;maxdepth=max(maxdepth,len(p0));J={i for a in u for i in L[a]}
   if Q.budget>1:
    # To claim completeness for wider debt, disjoint neighbors would need
    # coverage too. The default +1 closure is the complete one here.
    J.update((i for i in range(len(V))if i not in J and i%15==count%15))
   for j in sorted(J):
    z=add(u,V[j]);d=delta(z,M,N)
    if d>Q.budget or not z:continue
    k=tuple(sorted(z.items()))
    if k in seen:continue
    seen.add(k);C[len(p0)+1,d]+=1
    if d<=0:
     T=make(z,M,N,h);r=153+d
     assert len(T)==r and tensor(T)==ref
     X=Path(f'FMM-A2095-KW-star-closure-r{r}-verified-F2-axis{h}.txt')
     with X.open('x')as file:
      file.write(f'6 6 6 {r}\n')
      for v in T:file.write(' '.join(map(str,v))+'\n')
     print('VERIFIED',r,h,p0+[j],flush=True);ok=True;break
    q.append((z,p0+[j]))
   if ok:break
  A=dict(axis=h,native_patches=len(V),visited=count,known=len(seen),frontier=len(q),maxdepth=maxdepth,stats=[[list(k),v]for k,v in sorted(C.items())],verified=ok)
  print(A,flush=True);R.append(A)
  if ok:break
 with Path(Q.output).open('x')as file:json.dump(dict(source=p,budget=Q.budget,series=R),file,indent=2)
if __name__=='__main__':main()
