#!/usr/bin/env python3
"""Exact row-scale dyadic quantization and selected forward error fixtures."""
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
rt=Path(__file__).parent
R=random.Random(878001);S={}
def hit(s):S[s]=S.get(s,0)+1

def pow2(k):return F(1<<k) if k>=0 else F(1,1<<-k)
def ceil_log2(q):
 u=q.numerator.bit_length()-q.denominator.bit_length()
 return u+(q>pow2(u))
def quant(v,p,t):
 mx=max(map(abs,v));rho=pow2(ceil_log2(mx)) if mx else F(1)
 step=rho*pow2(-p-t)
 ints=[round(x/step) for x in v]
 assert max(map(abs,ints))<=1<<(p+t)
 a=[step*x for x in ints]
 for x,y in zip(v,a):assert abs(x-y)<=step/2
 return a,step,ints

def dot(a,b):return sum(u*v for u,v in zip(a,b))
for m in range(90):
 N=3+m%3;w=1+R.randrange(11);p=2+R.randrange(15);t=((w-1).bit_length()+1)//2
 assert 2**(2*t)>=w and (not t or 2**(2*t-2)<w)
 u=pow2(-p)
 A=[[F(R.randrange(-61,62))*pow2(R.randrange(-450,451)) for _ in range(w)] for i in range(N)]
 B=[[F(R.randrange(-61,62))*pow2(R.randrange(-450,451)) for _ in range(w)] for j in range(N)]
 AA=[quant(v,p,t) for v in A];BB=[quant(v,p,t) for v in B]
 Q=1<<(2*(p+t)+(w-1).bit_length()+2)
 for i,j in product(range(N),repeat=2):
  if R.randrange(5)==0:continue
  a,sa,ai=AA[i];b,sb,bi=BB[j];val=dot(ai,bi) % Q
  if val>=Q//2:val-=Q
  assert val==dot(ai,bi) and val*sa*sb==dot(a,b)
  exact=dot(A[i],B[j]);num=(val*sa*sb-exact)**2
  assert num<=(2*u+u*u)**2*dot(A[i],A[i])*dot(B[j],B[j])
  hit('exact_modular_selected_error_certificates')
# Zero output despite target nonzero: establishes only normwise scope.
p=6;t=1
A=[F(1),pow2(-p-3)];B=[F(0),F(1)]
a,_,_=quant(A,p,t);b,_,_=quant(B,p,t)
assert dot(a,b)==0 and dot(A,B)>0;hit('tiny_componentwise_falsifier')
# Word semantic skipping for an enormous scale gap without materializing it.
# q = m*2^d and |m|<2^k. If d < -(k+1), |q|<1/2, nearest integer is zero.
for exponent_gap in (2**16,2**30,2**48,2**60):
 for m in (-15,1,7,23):
  d=-(exponent_gap-100);assert d<-(abs(m).bit_length()+1)
  hit('unmaterialized_exponent_gap_controls')
(rt/'SELECTED-DOT-ROWCOLUMN-QUANTIZATION-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
