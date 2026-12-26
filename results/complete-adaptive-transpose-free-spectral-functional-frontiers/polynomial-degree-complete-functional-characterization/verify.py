#!/usr/bin/env python3
"""Exact finite-dimensional dual/primal and high-order tail controls."""
from fractions import Fraction as F
import math, json, random
from collections import Counter
R=random.Random(2612261314); C=Counter()
def sgn(x):return 1 if x>0 else -1
def evalp(coeff,x):
 z=F(0)
 for t in reversed(coeff):z=z*x+t
 return z
for K in range(0,21):
 for trial in range(4):
  xs=sorted(R.sample(range(3,240),K+2))
  xs=[F(x,37) for x in xs]
  lam=[]
  for j,x in enumerate(xs):
   lam.append(1/math.prod(x-y for i,y in enumerate(xs) if i!=j))
  for j in range(K+1):
   assert sum(t*x**j for t,x in zip(lam,xs))==0
   C['literal_matched_monomials']+=1
  eps=F(trial+1,19); margin=eps*F(3,2)
  E=2*eps
  for relative in (False,True):
   coeff=[F(1+R.randint(0,8),R.randint(1,8)) for j in range(K+1)]
   ps=[evalp(coeff,x) for x in xs]
   if relative:
    fs=[p/(1-E*sgn(w)) for p,w in zip(ps,lam)]
    wgt=fs
   else:
    fs=[p+E*sgn(w) for p,w in zip(ps,lam)]
    wgt=[F(1) for _ in xs]
   z=[w/sum(abs(v)*h for v,h in zip(lam,wgt)) for w in lam]
   assert sum(abs(v)*h for v,h in zip(z,wgt))==1
   assert max(abs(f-p)/w for f,p,w in zip(fs,ps,wgt))==E
   assert sum(v*f for v,f in zip(z,fs))==E
   C['exact_primal_dual_values']+=3
   for j in range(K+1):
    assert sum(v*x**j for v,x in zip(z,xs))==0
    C['dual_annihilation']+=1
   mass=sum(v for v in z if v>0); assert mass==-sum(v for v in z if v<0)
   yp=[max(F(0),v)/mass for v in z]; yn=[max(F(0),-v)/mass for v in z]
   assert sum(yp)==sum(yn)==1
   hp=sum(v*f for v,f in zip(yp,fs)); hn=sum(v*f for v,f in zip(yn,fs))
   if relative:
    assert (hp-hn)/(hp+hn)==E>margin
    assert (1+margin)*hn<(1-margin)*hp
   else:
    assert hp-hn==2*E>2*margin
    assert hn+margin<hp-margin
   C['strict_output_intervals']+=1
   # Literal baseline fraction small enough to preserve desired relative gap.
   ell=xs[0]; fell=fs[0]
   eta=F(1,2)
   while True:
    H=(1-eta)*hp+eta*fell; L=(1-eta)*hn+eta*fell
    if ((1+eps)*L<(1-eps)*H if relative else L+eps<H-eps):break
    eta/=2
   assert 0<eta<=F(1,2)
   C['baseline_strict_gap']+=1
   alpha=[(x-ell)/ell for x in xs]
   for j in range(K+1):
    assert sum(v*x**j for v,x in zip(yp,alpha))==sum(v*x**j for v,x in zip(yn,alpha))
    # moment matching of full mixed baseline law as well
    assert (1-eta)*sum(v*x**j for v,x in zip(yp,xs))+eta*ell**j==(1-eta)*sum(v*x**j for v,x in zip(yn,xs))+eta*ell**j
    C['scaled_and_baseline_moments']+=2
   if K>=2:
    H0=max(F(1),max(alpha)); S=F(2+trial)
    t=F(1)/(2*S*H0)
    moments=[sum((u-v)*x**j for u,v,x in zip(yp,yn,alpha)) for j in range(K+8)]
    assert moments[:K+1]==[0]*(K+1)
    for q in (1,3,8):
     c=F(1); co=[]
     for j in range(len(moments)):
      co.append(c);c*=F(q+2*j,2*(j+1))
     actual=sum(co[j]*moments[j]**2*t**(2*j) for j in range(len(co)))
     assert actual==sum(co[j]*moments[j]**2*t**(2*j) for j in range(K+1,len(co)))
     base=H0**2*t*t
     tail=sum(co[j]*base**j for j in range(K+1,len(co)))
     tilted=sum(co[j]*(S*base)**j for j in range(len(co)))
     assert actual<=4*tail<=4*tilted/S**(K+1)
     C['sharper_tilt_cancellation']+=2
print(json.dumps(dict(C),sort_keys=True,indent=2))
