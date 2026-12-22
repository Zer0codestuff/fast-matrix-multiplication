#!/usr/bin/env python3
"""Finite cubic shared debit: exact signed groups and a non-PSD signed tape."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json
rt=Path(__file__).parent
p=(rt/'replay_matching_tape_psd_growth.py').read_text();ns={}
exec(p[:p.index('checks=0')],ns)
mul=ns['mul'];S=Counter()

def check(H,q,d):
 Q=sum(q)
 assert sum(H)*d*d>=Q**3
 # Rigorous upper bound on the reciprocal square root terms by rational grid.
 K=10**14;u=F(0)
 for h,r in zip(H,q):
  if r:
   assert h>0
   x=F(r**3,h);s=isqrt(x.numerator*K*K//x.denominator)
   u+=F(s,K) if s*s*x.denominator==x.numerator*K*K else F(s+1,K)
 assert u<=d
 return u

for h,w in [(1,2),(2,2),(2,3),(2,5),(3,3),(3,6),(3,9)]:
 L=2**h;k=L*L;d=L*(w-1)
 H=[0]*k
 for l,z in product(range(w-1),range(L)):
  group=[j for j in range(k) if ((j%L)^mul(l,j//L,h))==z]
  assert len(group)==L
  for j in group:H[j]+=L*L
  S['exact_class_group_norms']+=1
 q=[w-1]*k
 assert check(H,q,d)==d and sum(H)*d*d==sum(q)**3
 # For p=2, all λ_g=L^1.5, exact check after squaring.
 assert d**3*L**3==sum(q)**3
 S['sharp_uniform_signed_tapes']+=1

# A tape over 4 matched positions, width 3, with shared atoms of non-symmetric
# own blocks. Private counts vary and there are negative shared decode weights.
k=4;w=3
q=[2,2,1,0];d=3;d0=[1,1,2,3]
A0=[1,1,0];B0=[1,0,0];A1=[0,1,0];B1=[1,-1,0];A2=[1,-1,0];B2=[0,1,0]
allg=[(A0*k,B0*k,[1,1,0,0]),(A1*k,B1*k,[-1,-1,0,0]),(A2*k,B2*k,[0,0,0,0])]
# At i=2 use only one PSD shared rank-one atom; at i=3 use no shared.
a=allg[2][0].copy();b=allg[2][1].copy();a[6:9]=[1,0,0];b[6:9]=[1,0,0]
allg[2]=(a,b,[0,0,1,0]);H=[0]*k
for a,b,c in allg:
 for i in range(k):H[i]+=abs(c[i])*sum(map(abs,a))*sum(map(abs,b))
assert check(H,q,d)<d
terms=allg.copy()
for i in range(k):
 for l in range(w-d0[i],w):
  v=[0]*(k*w);v[i*w+l]=1;c=[0]*k;c[i]=1;terms.append((v,v.copy(),c))

def coef(terms):
 out=Counter()
 for a,b,c in terms:
  for i0,j0,e in product(range(k*w),range(k*w),range(k)):
   if a[i0]*b[j0]*c[e]:out[i0,j0,e]+=a[i0]*b[j0]*c[e]
 return {key:v for key,v in out.items() if v}
T=coef(terms);goal={(i*w+l,i*w+l,i):1 for i in range(k) for l in range(w)}
assert all(T[e]==1 for e in goal)
for (i,j,e),val in T.items():
 if (i,j,e) in goal:continue
 assert (i//w,j//w)!=(e,e) # no corrections are needed in any own diagonal block
 pa=[0]*(k*w);pb=[0]*(k*w);pc=[0]*k;pa[i]=1;pb[j]=1;pc[e]=-val;terms.append((pa,pb,pc))
 S['independent_offtarget_monomial_corrections']+=1
assert coef(terms)==goal
S['nonPSD_signed_exact_diagonal_coefficients']=k*w*w
out={**S,'nonPSD_growth':H,'nonPSD_private_counts':d0}
(rt/'MATCHING-TAPE-SHARED-GROWTH-CUBIC-BARRIER-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
