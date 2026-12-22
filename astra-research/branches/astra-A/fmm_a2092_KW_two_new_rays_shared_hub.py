"""A2092: exact shared-hub double activation using two independent
rank-one cancelling donor matrices and two genuinely new slice rays."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,mat_rank,factor
from fmm_a2063_KW_two_plus_four_packet_circuits import span
from fmm_a2018_KW25_binary_full_shell import tensor

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--save',type=int,default=10)
 P.add_argument('--output',default='FMM-A2092-KW-shared-hub-two-new-rays-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F))
 E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=E['packets'];MP={i:q for q,I in enumerate(K)for i in I}
 R=[];found=0;best=999
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;B=grouped(F,h);D={v for v,m,I in B}
  G=[factor(m)for v,m,I in B]
  H=[defaultdict(list),defaultdict(list)];C=Counter();local=[]
  for i,V in enumerate(G):
   for j in (0,1):
    for w in span([t[j]for t in V]):H[j][w].append(i)
  for i,j in combinations([q for q,X in enumerate(G)if len(X)==1],2):
   if MP[B[i][2][0]]==MP[B[j][2][0]]:continue
   u,v=G[i][0];x,y=G[j][0]
   S=set(H[0][u^x])|set(H[1][v^y])
   for k in S:
    packs=[MP[B[q][2][0]]for q in (i,j,k)]
    if len(set(packs))<3:continue
    z=B[k][0]^B[i][0];w=B[k][0]^B[j][0]
    if z in D or w in D:continue
    M=B[i][1]^B[j][1]^B[k][1]
    d0=mat_rank(M)-len(G[k])
    C['delta '+str(d0)]+=1
    if d0>1:continue
    s0={q for t in (i,j,k)for q in B[t][2]}
    vv=[(B[k][0],M),(z,B[i][1]),(w,B[j][1])]
    U=[t for l,t in enumerate(F)if l not in s0]
    for ray,m in vv:
     for x0,y0 in factor(m):
      f=[0,0,0];f[h]=ray;f[a]=x0;f[b]=y0;U.append(f)
    r=len(U);assert r==153+d0
    assert tensor(U)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
    root=dict(axis=h,rank=r,packets=packs,groups=[i,j,k],native=[B[t][2]for t in (i,j,k)],new_rays=[z,w])
    if r<best or found<Q.save:
     with Path(f'FMM-A2092-KW-shared-hub-r{r}-verified-F2-{found}.txt').open('x')as file:
      file.write(f'6 6 6 {r}\n')
      for t in U:file.write(' '.join(map(str,t))+'\n')
     root['file']=f'FMM-A2092-KW-shared-hub-r{r}-verified-F2-{found}.txt'
     found+=1;best=min(best,r);print('VERIFIED',root,flush=True)
    local.append(root)
  R.append(dict(axis=h,counts=C,seeds=local));print(h,C,flush=True)
 with Path(Q.output).open('x')as file:json.dump(dict(source=p,best=best,rows=R),file,indent=2)
if __name__=='__main__':main()
