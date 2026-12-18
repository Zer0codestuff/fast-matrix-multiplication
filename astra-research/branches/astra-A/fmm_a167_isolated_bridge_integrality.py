"""Finite-prime tests and exact verification for D13's single native-pool bridge."""
from fmm_a162_rational_rescaling_pool import *
from fmm_a164_D13_native_bridge_kernel import independent
from fmm_a06_quotient_flip import Elim
def v(v,sh,p=None):
    if p is None:return {e:c for e,c in sp((v,1),sh)}
    return {e:c%p for e,c in sp((v,1),sh) if c%p}
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('d13',type=Path);p.add_argument('bridge',type=Path);p.add_argument('output',type=Path);p.add_argument('native',nargs='+',type=Path)
  a=p.parse_args()
  sh,T=data(a.d13);U=[primitive_triple(z) for z in T];L=list(z[0] for z in U)
  E=set()
  for f in a.native:
     s,V=srcdata(f);assert s==sh;E.update(primitive_triple(t)[0] for t in V)
  Q=sorted(E);B=json.loads(a.bridge.read_bytes());assert B['independent_nonzero_d13_support']==1
  (i,scale),=B['independent_d13_weights'];F0=dict(v(L[i],sh))
  F0={q:int(w)*scale for q,w in F0.items()}
  for j,k in B['independent_native_weights']:
     for e,w in v(Q[j],sh).items():F0[e]=F0.get(e,0)+w*k
  assert not any(F0.values())
  factors=[];p0=abs(scale);d=2
  while d*d<=p0:
     if p0%d==0:
        factors.append(d)
        while p0%d==0:p0//=d
     d+=1
  if p0>1:factors.append(p0)
  rows=[];must=[]
  for p0 in sorted(set([2,3,5,7,*factors])):
     J=independent(Q,sh,p0)
     E=Elim([v(Q[j],sh,p0) for j in J],p0)
     w,_=E.reduce(v(L[i],sh,p0));ok=not w
     r=dict(prime=p0,rank=len(J),bridge_in_native_span=ok,residual_support=len(w))
     print(r,flush=True);rows.append(r)
     if not ok:must.append(p0)
  from math import prod
  with a.output.open('x') as q:json.dump(dict(format=sh,verified_relation=True,bridge_slot=i,bridge_relation_scale=scale,
    exact_check=rows,coefficient_must_be_divisible_by=prod(must),
    scope='Any integral combination with this the only D13 primitive direction and the given native pool forces the bridge coefficient divisible by these primes, by mod-p nonmembership.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
