"""A2073: exact longer binary circuit planes and actual small residual checks."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import argparse,json,time
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,circuits,lower,seek,factor
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def longer(A,up):
 P=defaultdict(list);S=circ=circuits(A);Q=set();tri={x for x in circ if x.bit_count()==3}
 for i,j in combinations(range(len(A)),2):P[A[i]^A[j]].append((1<<i)^(1<<j))
 T=defaultdict(list)
 for i,j,k in combinations(range(len(A)),3):
  sig=A[i]^A[j]^A[k];m=(1<<i)^(1<<j)^(1<<k)
  for n in P.get(sig,()):
   z=m^n
   if z.bit_count()==5:Q.add(z)
  if up>=6:
   for n in T[sig]:
    z=m^n
    if z.bit_count()==6 and not any(sum(1<<l for l in I)in tri for I in combinations(inds(z),3)):Q.add(z)
   T[sig].append(m)
 return circ,sorted(Q)

def planes(A,B,lim):
 P=defaultdict(list);O=set()
 # At least one of the chosen generators is long. For a width cap of
 # 8, both long relations may still meet in only two positions.
 for x in A+B:
  idx=list(inds(x))
  for I in combinations(idx,max(1,len(idx)+5-lim)):
   P[tuple(I)].append(x)
 # Index by pairs for length >=5 pairs, additionally by singleton
 # when the actual lengths can fit the target width.
 # Separate a small dictionary for all short relations.
 D=defaultdict(list)
 for x in A+B:
  idx=list(inds(x))
  for k in range(1,len(idx)):
   if k<max(1,len(idx)+3-lim):continue
   for I in combinations(idx,k):D[I].append(x)
 for x in B:
  idx=list(inds(x))
  for k in range(max(1,len(idx)+3-lim),len(idx)):
   for I in combinations(idx,k):
    for y in D[I]:
     if x==y or ((x|y).bit_count()>lim):continue
     z=x^y
     if min((x&y).bit_count(),(x&z).bit_count(),(y&z).bit_count())==0:continue
     O.add(tuple(sorted((x,y,z))))
 return sorted(O,key=lambda r:((r[0]|r[1]).bit_count(),r))

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--axis',type=int,nargs='+',default=[0,1,2])
 P.add_argument('--long',type=int,default=5)
 P.add_argument('--width',type=int,default=8)
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--limit',type=int,default=7000)
 P.add_argument('--output',default='FMM-A2073-KW-longer-relation-planes-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F));t0=time.monotonic();R=[];Cache={};OK={}
 for h in Q.axis:
  V=grouped(F,h);A,B=longer([v[0]for v in V],Q.long)
  C=planes(A,B,Q.width)
  print('mode',h,'short',len(A),'long',len(B),'planes',len(C),flush=True)
  c=Counter();N=[];done=0
  for x,y,z in C:
   if z.bit_count()<=4 and x.bit_count()<=4 and y.bit_count()<=4:continue
   if done>=Q.limit or time.monotonic()-t0>=Q.seconds:break
   S=list(inds(x|y));H=[V[i]for i in S]
   J=tuple(sorted({q for v,w,I in H for q in I}));done+=1
   types=[(x>>i&1)|((y>>i&1)<<1)for i in S];n=len(J)
   if J not in OK:
    T=[F[i]for i in J];walk,I=pin(T);U,d=compact(tensor([T[i]for i in I]));r=len(I)
    key=d,r,frozenset(U)
    if key not in Cache:Cache[key]=check(U,d,r)if r else ['all pins']
    OK[J]=dict(pins=walk,rest=I,d=d,r=r,proof=Cache[key])
   g=OK[J]
   if g['proof']:
    c[len(S),'closed tensor']+=1;continue
   M=[u for v,u,j in H];lb=lower(M,types)
   if lb==n:c[len(S),'closed paired']+=1;continue
   c[len(S),'open']+=1
   N.append(dict(groups=S,types=types,products=J,local=g,lower=lb))
   ans=seek(M,types,n)
   if ans is None:continue
   a,b=(h+1)%3,(h+2)%3;X,Y,r=ans
   G=[t for i,t in enumerate(F)if i not in set(J)]
   for typ,(f,m,_)in zip(types,H):
    m0=m^(X if typ&1 else 0)^(Y if typ&2 else 0)
    for u,v in factor(m0):
     t=[0,0,0];t[h]=f;t[a]=u;t[b]=v;G.append(t)
   assert len(G)<=152 and tensor(G)=={(6*i+j,6*j+k,6*k+i)for i,j,k in __import__('itertools').product(range(6),repeat=3)}
   with Path(f'FMM-A2073-KW-longer-relation-r{len(G)}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {len(G)}\n')
    for t in G:file.write(' '.join(map(str,t))+'\n')
   print('VERIFIED',len(G),h,S,types,flush=True)
   break
  print('mode',h,'done',done,c,'compact',len(Cache),flush=True)
  R.append(dict(mode=h,lencirc=len(A),lencirc_long=len(B),available=len(C),floor=done,tally=[[list(k),v]for k,v in sorted(c.items())],open=N))
 with Path(Q.output).open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
