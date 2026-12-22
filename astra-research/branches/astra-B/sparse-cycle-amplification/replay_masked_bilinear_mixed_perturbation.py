#!/usr/bin/env python3
"""Exact Rademacher moments and attained independent-product perturbations."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import random,json
rt=Path(__file__).parent
p=(rt/'replay_masked_bilinear_growth_tradeoff.py').read_text();ns={'__file__':str(rt/'replay_masked_bilinear_growth_tradeoff.py')}
exec(p[:p.index('sl,su=growth(D)')],ns)
D=ns['D'];E=ns['E'];R=random.Random(301147);S=Counter()

def dot(a,b):return sum(u*v for u,v in zip(a,b))
def sq(x):return sum(u*u for u in x)
K=10**14
def sqrtceil(x):
 x=F(x);s=isqrt(x.numerator*K*K//x.denominator)
 return F(s,K) if s*s*x.denominator==x.numerator*K*K else F(s+1,K)
for dim in range(1,9):
 states=list(product((-1,1),repeat=dim))
 for _ in range(40):
  a=[R.randrange(-8,9) for _ in range(dim)];A=[dot(a,x) for x in states]
  m1=F(sum(map(abs,A)),len(A));m2=F(sum(x*x for x in A),len(A));m4=F(sum(x**4 for x in A),len(A))
  assert m2==sq(a) and m4<=3*m2*m2 and 3*m1*m1>=m2
  S['exact_Rademacher_moments']+=1

# Strassen on four actual physical outputs. Check exact sign maxima for
# selected helpers only, and the adversarial product signs via explicit perturbation.
H=D[:4];states=list(product((-1,1),repeat=4));u=F(1,1000);out=[]
for e in range(4):
 gain=lambda A,B:sum(abs(c[e]*dot(a,A)*dot(b,B)) for a,b,c in H)
 z,A,B=max((gain(A,B),A,B) for A,B in product(states,repeat=2))
 Jupper=sum(abs(c[e])*sqrtceil(sq(a)*sq(b)) for a,b,c in H)
 assert 3*z>=Jupper
 original=sum(c[e]*dot(a,A)*dot(b,B) for a,b,c in D)
 err=sum(u*abs(c[e]*dot(a,A)*dot(b,B)) for a,b,c in H)
 perturbed=0
 for g,(a,b,c) in enumerate(D):
  s=dot(a,A)*dot(b,B);delta=u if c[e]*s>=0 else -u
  perturbed+=c[e]*s*(1+int(g<len(H))*delta)
 assert perturbed-original==err==u*z
 out.append(z);S['exact_adversarial_output_errors']+=1

# Complete template for two-lane group tape: exact direct and bank corrections.
# q_i=1, one shared helper supported on a k-edge matching, gives J_i= k.
for k in range(2,20):
 aa=[(1,1)]*k;bb=[(1,-1)]*k
 a0=lambda i:aa[i][0];a1=lambda i:aa[i][1]
 b0=lambda i:bb[i][0];b1=lambda i:bb[i][1]
 shared=sum(a0(j) for j in range(k))*sum(b0(j) for j in range(k))
 assert shared==k*k
 for i in range(k):
  want=a0(i)*b0(i)+a1(i)*b1(i)
  private=(a1(i)+sum(a0(j) for j in range(k) if j!=i))*(-b1(i)+sum(b0(j) for j in range(k) if j!=i))
  exact=shared-private; bank=want-exact # only off-target polynomial terms survive
  perturbed=(1+u)*shared-(1-u)*private+bank
  assert perturbed-want==2*u*k*k
  S['exact_matching_output_perturbations']+=1
info={**S,'Strassen_helpers_exact_output_sign_maxima':out}
(rt/'MASKED-BILINEAR-MIXED-GROWTH-PRODUCT-PERTURBATION-REPLAY.json').write_text(json.dumps(info,indent=2)+'\n');print(info)
