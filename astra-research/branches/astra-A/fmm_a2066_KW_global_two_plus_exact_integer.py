"""A2066: lifts 828 actual four-native-contact relations over integers
and materializes the two-plus global gate over arbitrary rings."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import hashlib,json
from fmm_a2039_KW_rational_conic_reduction import load,mul,plus
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1237_portal_native_shears import brent,dump_tape

def gate(F,h,I,C,o,s):
 i,j,k,l=I;u,v=o;alpha,beta,gamma,delta=C
 # First pair alpha*x+beta*y agrees with -gamma*u-delta*v.
 gamma,delta=-gamma,-delta
 if u:i,j=j,i;alpha,beta=beta,alpha
 if v:k,l=l,k;gamma,delta=delta,gamma
 T=[list(t)for t in F];z=plus(mul(alpha,T[i][h]),T[j][h],beta)
 assert z and z==plus(mul(gamma,T[k][h]),T[l][h],delta)
 a,b=(h+1)%3,(h+2)%3
 A=T[i].copy();B=T[k].copy()
 A[h]=T[j][h];A[a]=mul(-beta/alpha,A[a])
 B[h]=T[l][h];B[a]=mul(-delta/gamma,B[a])
 T[i][h]=T[k][h]=z
 T[i][a]=mul(1/alpha,T[i][a]);T[k][a]=mul(1/gamma,T[k][a])
 T[i][a]=plus(T[i][a],T[k][a],s)
 T[k][b]=plus(T[k][b],T[i][b],-s)
 return [t for t in T+[A,B]if all(t)]

def canon(T):
 def line(v):
  j=min(v);z=v[j]
  return z,tuple((i,w/z)for i,w in sorted(v.items()))
 def term(t):
  z=Q(1);V=[]
  for v in t:
   w,a=line(v);z*=w;V.append(a)
  return z,tuple(V)
 return tuple(sorted(term(t)for t in T))

def main():
 p,F=next(load());Z=json.load(open('FMM-A2064-KW-global-two-plus-constructive-seed-metadata.json'))
 assert p==Z['source']
 S=set();J=[];ref=tensor(F)
 for o in Z['exact_characteristic_zero_relations']:
  I=o['indices'];h=o['axis'];C=list(map(Q,o['relation']))
  for u,v in product(range(2),repeat=2):
   for t in [-1,1]:
    V=gate(F,h,I,C,(u,v),Q(t))
    x=canon(V)
    if x in S:continue
    S.add(x)
    w=max(abs(z)for x in V for a in x for z in a.values())
    assert all(z.denominator==1 for x in V for a in x for z in a.values())
    if len(J)<10:assert tensor(V)==ref and brent(V)==6**6
    J.append(dict(source=p,I=I,h=h,ratio=o['relation'],orientation=[u,v],shear=t,terms=len(V),max=w))
    # Save a small reproducible physical control panel, not thousands of
    # equivalent large JSON files. All other traces reconstruct exactly.
    if len(J)<=16:
     with Path(f'FMM-A2066-KW-native-two-plus-Z-{len(J)-1}.txt').open('x')as file:
      file.write(f'6 6 6 {len(V)}\n')
      for a in range(3):
       for x in V:file.write(' '.join(str(x[a].get(j,0))for j in range(36))+'\n')
 print('exact reconstructible integer seeds',len(J),flush=True)
 with Path('FMM-A2066-KW-native-two-plus-integer-traces.json').open('x')as file:json.dump(J,file,indent=2,default=str)
if __name__=='__main__':main()
