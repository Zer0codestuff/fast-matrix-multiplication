"""A2075: constructive pilot of two longer coefficient circuits whose
union genuinely engages new multi-packet matrix banks."""
from pathlib import Path
from itertools import product
from random import Random
from collections import Counter,defaultdict
import argparse,json,time
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,lower,seek,factor
from fmm_a2073_KW_longer_relation_planes import longer
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--samples',type=int,default=12000)
 P.add_argument('--output',default='FMM-A2075-KW-six-circuit-high-ceiling-result.json')
 Q=P.parse_args();p,F=next(load());F=list(map(enc,F));t0=time.monotonic();Z=[];C0={};sig0=set()
 rng=Random(2075)
 for h in range(3):
  B=grouped(F,h);A,C=longer([v for v,m,I in B],6);C=[x for x in C if x.bit_count()==6]
  M=defaultdict(list);G=sum(1<<i for i,(v,m,I)in enumerate(B)if len(I)>1)
  for x in C:
   for j in inds(x):M[j].append(x)
  H=sorted(C,key=lambda x:((x&G).bit_count(),x),reverse=True)
  print('mode',h,'six circuits',len(C),'max large groups',max((x&G).bit_count()for x in C),flush=True)
  O=[];Tally=Counter();q0=0;limit=Q.seconds/3.0
  while len(O)<80 and q0<Q.samples and time.monotonic()-t0<(h+1)*limit:
   pool=H[:max(1,len(H)//8)]if rng.randrange(3) else H
   x=rng.choice(pool);j=rng.choice(list(inds(x)));y=rng.choice(M[j])
   if x==y:continue
   z=x^y;V=tuple(sorted((x,y,z)))
   if not (9<=(x|y).bit_count()<=10):continue
   if (h,V)in sig0:continue
   sig0.add((h,V));q0+=1
   I=list(inds(x|y));T=[B[i]for i in I];J=tuple(sorted(k for v,m,W in T for k in W))
   K0=[F[i]for i in J];pinwalk,R=pin(K0);F0=[K0[i]for i in R];W,d=compact(tensor(F0));r=len(R)
   sig=d,r,frozenset(W)
   if sig not in C0:C0[sig]=check(W,d,r)if r else ['all pins']
   proof=C0[sig];Tally[len(J),bool(proof)]+=1
   if proof:continue
   M0=[m for v,m,k in T];typ=[(x>>i&1)|((y>>i&1)<<1)for i in I]
   lb=lower(M0,typ)
   if lb==len(J):continue
   o=dict(groups=I,products=J,pins=pinwalk,rest=R,shape=d,r=r,type=typ,lower=lb);O.append(o)
   ans=seek(M0,typ,len(J))
   if not ans:continue
   X,Y,s=ans;a,b=(h+1)%3,(h+2)%3
   G0=[t for i,t in enumerate(F)if i not in set(J)]
   for typ0,(f,m,_) in zip(typ,T):
    w=m^(X if typ0&1 else 0)^(Y if typ0&2 else 0)
    for u,v in factor(w):
     z=[0,0,0];z[h]=f;z[a]=u;z[b]=v;G0.append(z)
   assert len(G0)<=152 and tensor(G0)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
   with Path(f'FMM-A2075-KW-six-circuit-r{len(G0)}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {len(G0)}\n')
    for t in G0:file.write(' '.join(map(str,t))+'\n')
   print('VERIFIED',len(G0),h,I,flush=True)
   break
  print('axis',h,'tested',q0,'opened',len(O),'cache',len(C0),Tally,flush=True)
  Z.append(dict(axis=h,source=p,available_circuits=len(C),tested=q0,counts=[[list(k),v]for k,v in sorted(Tally.items())],open=O))
 with Path(Q.output).open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
