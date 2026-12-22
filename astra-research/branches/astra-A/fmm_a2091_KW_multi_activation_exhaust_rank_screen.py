"""A2091: complete low-cost multi-pair activation screen on the new chart."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,time,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,mat_rank,factor
from fmm_a2085_KW_minimum_new_ray_activation import pair_candidates
from fmm_a2027_KW_nonuniform_sections import tensor,dyad
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--output',default='FMM-A2091-KW-multi-pair-low-cost-exact-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F))
 E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=E['packets'];MP={i:q for q,I in enumerate(K)for i in I}
 R=[];found=0;T0=time.monotonic();A0=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;B=grouped(F,h);D={v for v,m,I in B}
  H=defaultdict(list);S=Counter()
  for i,j in combinations(range(len(B)),2):
   x,A,I=B[i];y,C,J=B[j];z=x^y
   if z in D or MP[I[0]]==MP[J[0]]:continue
   H[z].append((i,j))
  print(h,'new rays by presenting pairs',Counter(map(len,H.values())),flush=True)
  for z,L in sorted(H.items(),key=lambda z:-len(z[1])):
   if len(L)<3:break
   if time.monotonic()-T0>Q.seconds:break
   V={};P=[factor(B[i][1])+factor(B[j][1])for i,j in L]
   for m in range(3,len(L)+1):
    for I in combinations(range(len(L)),m):
     # Input family: all cross-packet native pairs of the same new z,
     # with at least four distinct old packets genuinely touched.
     active={MP[B[i][2][0]]for x in I for i in L[x]}
     if len(active)<4:continue
     S[f'{m} pairs tested']+=1
     P0=[t for j in I for t in P[j]];d0=len(P0)
     defect=2*d0-rank([x for x,y in P0])-rank([y for x,y in P0])
     if m-defect>1:
      S[f'{m} rejected by rank']+=1;continue
     rmax=defect+2-m
     Q0=[]
     for j in I:
      if j not in V:
       i,k=L[j]
       V[j]=[(u,mat_rank(u))for u in pair_candidates(B[i][1],B[k][1])]
      Q0.append([(u,r)for u,r in V[j]if r<=rmax])
     q0=0;gl=0
     for f in product(*Q0):
      q0+=1
      if sum(t for _,t in f)-defect>1:continue
      gl+=1
      corr=[u for u,k in f];w=0
      for u in corr:w^=u
      rr=mat_rank(w)
      if rr>1:continue
      rows=[(i,u)for k,u in zip(I,corr)for i in L[k]]
      retain=set(i for i,u in rows);G=[t for j,t in enumerate(F)if all(j not in B[i][2]for i in retain)]
      for i,u in rows:
       f,v,J=B[i]
       for x,y in factor(v^u):
        t=[0,0,0];t[h]=f;t[a]=x;t[b]=y;G.append(t)
      for x,y in factor(w):
       t=[0,0,0];t[h]=z;t[a]=x;t[b]=y;G.append(t)
      assert len(G)==153+rr and tensor(G)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
      with Path(f'FMM-A2091-KW-multi-pair-r{153+rr}-verified-F2-{found}.txt').open('x')as file:
       file.write('6 6 6 '+str(153+rr)+'\n')
       for t in G:file.write(' '.join(map(str,t))+'\n')
      print('VERIFIED',h,m,'presentations, packs',sorted(active),'axis ray',z,'added rank',rr,flush=True)
      R.append(dict(axis=h,z=z,group_ids=[L[i]for i in I],coordinates=corr,packets=sorted(active),file=f'FMM-A2091-KW-multi-pair-r{153+rr}-verified-F2-{found}.txt'))
      found+=1
     S[f'{m} triples direct terms']+=q0;S[f'{m} triples tested']+=gl
  print('mode',h,S,flush=True);A0.append(dict(mode=h,counts=S))
 with Path(Q.output).open('x')as file:json.dump(dict(source=p,solutions=R,counts=A0),file,indent=2)
if __name__=='__main__':main()
