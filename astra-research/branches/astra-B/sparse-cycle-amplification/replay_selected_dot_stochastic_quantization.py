#!/usr/bin/env python3
"""Exact small-dyadic probability laws for rowwise stochastic grid conversion."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
R=random.Random(479416);S=Counter()
def p2(k):return F(1<<k) if k>=0 else F(1,1<<-k)
def scale(v,p):
 c=max(map(abs,v));
 if not c:return p2(-p)
 e=c.numerator.bit_length()-c.denominator.bit_length();e+=c>p2(e)
 return p2(e-p)

def rnd(a,d):
 s=1 if a>=0 else -1;z=abs(a)/d;m=z.numerator//z.denominator;f=z-m
 p0={s*d*m:1-f}
 if f:p0[s*d*(m+1)]=f
 assert sum(x*v for x,v in p0.items())==a
 var=sum(v*(x-a)**2 for x,v in p0.items())
 assert var<=min(d*d/4,d*abs(a))
 S['exact_one_entry_quantizers']+=1
 return p0,var
for rep in range(160):
 w=R.randrange(1,5);p=R.randrange(1,8);u=p2(-p)
 A=[F(R.randrange(-15,16))*p2(R.randrange(-8,7)) for _ in range(w)]
 B=[F(R.randrange(-15,16))*p2(R.randrange(-8,7)) for _ in range(w)]
 da=scale(A,p);db=scale(B,p);pmf={F(0):F(1)};var=F(0)
 for a,b in zip(A,B):
  qA,vA=rnd(a,da);qB,vB=rnd(b,db);new=defaultdict(F)
  for y,x,z in product(pmf,qA,qB):new[y+x*z]+=pmf[y]*qA[x]*qB[z]
  pmf=new;var+=vA*b*b+a*a*vB+vA*vB
 true=sum(a*b for a,b in zip(A,B));Ha=sum(a*a for a in A);Hb=sum(b*b for b in B)
 assert sum(pmf.values())==1 and sum(y*z for y,z in pmf.items())==true
 assert sum(z*(y-true)**2 for y,z in pmf.items())==var<=6*u*u*Ha*Hb
 S['exact_convolved_unbiased_dot_variances']+=1
# Exact finite-depth lexicographic Bernoulli (ties have probability zero in
# infinite bit model; u=threshold finite prefix accepts iff integer u<f).
for q in range(1,10):
 for m in {0,1,(1<<q)//2,(1<<q)-1}:
  bits=tuple((m>>(q-i-1))&1 for i in range(q));count=0
  for x in product((0,1),repeat=q):count+=x<bits
  assert count==m;S['exact_lexicographic_Bernoulli']+=1
Path(__file__).with_name('SELECTED-DOT-STOCHASTIC-ROWCOLUMN-QUANTIZATION-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
