"""A2093: constructive exact native-star relocations with larger hubs."""
from itertools import product,combinations
from pathlib import Path
from collections import defaultdict,Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,rem
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,mat_rank,factor
from fmm_a2018_KW25_binary_full_shell import tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 p,F=next(load());F=list(map(enc,F))
 E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=E['packets'];MP={i:q for q,I in enumerate(K)for i in I}
 R=[];found=0;best=999
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;B=grouped(F,h);D={v for v,m,I in B}
  G=[factor(m)for v,m,I in B];p0=[MP[I[0]]for v,m,I in B]
  L=[i for i,V in enumerate(G)if len(V)==1];C=Counter();seen=set();V0=[]
  def test(k,J):
   nonlocal found,best
   if len(set(p0[i]for i in (k,*J)))!=len(J)+1:return
   z=tuple([k,*sorted(J)])
   if z in seen:return
   seen.add(z)
   rays=[B[k][0]^B[i][0]for i in J]
   if any(x in D for x in rays):return
   M=B[k][1]
   for i in J:M^=B[i][1]
   r0=mat_rank(M);d=r0-len(G[k])
   C[len(G[k]),len(J),d]+=1
   if d>0:return
   S={j for i in (k,*J)for j in B[i][2]};T=[t for j,t in enumerate(F)if j not in S]
   kv=[(B[k][0],M)]+[(r,B[i][1])for r,i in zip(rays,J)]
   for f,m in kv:
    for u,v in factor(m):
     t=[0,0,0];t[h]=f;t[a]=u;t[b]=v;T.append(t)
   r=len(T);assert r==153+d and tensor(T)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
   rec=dict(axis=h,hub=k,donors=J,products=len(T),delta=d,packets=[p0[i]for i in (k,*J)])
   if r<best or found<12:
    name=f'FMM-A2093-KW-long-star-r{r}-verified-F2-{found}.txt'
    with Path(name).open('x')as file:
     file.write(f'6 6 6 {r}\n')
     for z0 in T:file.write(' '.join(map(str,z0))+'\n')
    rec['artifact']=name;found+=1;best=min(best,r);print('VERIFIED',rec,flush=True)
   V0.append(rec)
  for k,W in enumerate(G):
   if len(W)!=2:continue
   for mode in (0,1):
    P=basis([t[mode]for t in W]);H=defaultdict(list)
    for i in L:
     if p0[i]==p0[k]:continue
     z=rem(G[i][0][mode],P)
     if z:H[z].append(i)
    for u,J in H.items():
     for I in combinations(J,3):test(k,I)
  # A singleton hub and four singleton donors in five distinct packets
  # must have both combined marginals at least 3. To keep residual rank
  # <=1, Sylvester forces both marginal dimensions exactly 3.
  H=defaultdict(list)
  for i in L:H[G[i][0][0]].append(i)
  A=list(H);done=set()
  for a0,b0,c0 in combinations(A,3):
   if a0^b0==c0:continue
   P=tuple(sorted([a0,b0,c0,a0^b0,a0^c0,b0^c0,a0^b0^c0]))
   if P in done:continue
   if sum(v in H for v in P)<5:continue
   done.add(P)
   I=[i for v in P for i in H.get(v,[])]
   for J in combinations(I,5):
    if len(set(p0[i]for i in J))!=5 or rank([G[i][0][1]for i in J])>3:continue
    for k in J:test(k,[i for i in J if i!=k])
  print(h,C,'dense 3-planes',len(done),flush=True)
  R.append(dict(axis=h,counts=[[list(k),v]for k,v in sorted(C.items())],solutions=V0))
 with Path('FMM-A2093-KW-long-star-relocations-result.json').open('x')as file:json.dump(dict(source=p,best=best,rows=R),file,indent=2)
if __name__=='__main__':main()
