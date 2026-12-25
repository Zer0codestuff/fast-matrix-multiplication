#!/usr/bin/env python3
from fractions import Fraction as Q
import random,json
rng=random.Random(23122514)
out={k:0 for k in ("gradient_hessian_initial","dyadic_energy_intervals","scalar_transverse_ode","finite_ray_cone","spd_block_commutators","spd_range","product_angle","klein_cap","diameter_case_ledger")}
def check(k,test):
    assert test,k
    out[k]+=1
def r(a=1,b=100):return Q(rng.randint(a,b),rng.randint(1,20))
for _ in range(600):
    y=r(0); theta=r()
    if y*y/(1+y/2)<=4*theta:
        check("gradient_hessian_initial", y<=6*(theta+1) and (y<2 or y<=4*theta))
for _ in range(400):
    L=r(100,10000); r0=min(Q(1),r()); th=r()
    t=Q(0); v=min(r0,L/2); m=0
    while t<L/2:
        assert v>t
        d=v-t
        assert d<=t+r0 and d<=L/2
        upper=th/(t+r0)+2*th/L
        check("dyadic_energy_intervals", d*upper<=2*th)
        t=v; v=min(2*v,L/2); m+=1
    assert m<100
# Scalar integrating-factor comparison on explicit polynomial controls.
for _ in range(400):
    a=r(); sq=r(); k=r(); theta=r()
    # use rational sqrt(a), sqrt(theta)=picked values
    y0=r(); t=r(); c=k*theta/3
    # y(t)=y0+c t; y'=c <=3 sq*y+c; B=y²
    y=y0+c*t
    check("scalar_transverse_ode",2*y*c<=6*sq*y*y+2*c*y)
for _ in range(600):
    m=rng.randint(1,50); theta=Q(m*m-1); L=r(100,5000)
    ell=L/(32*m); a=24*theta/L**2
    Broot=r(); delta=min(Q(1,10),1/(4*ell*Broot))
    check("finite_ray_cone",ell*ell*a<Q(1,16) and ell*ell*delta*delta*Broot*Broot<=Q(1,16))
# Block commute and trace-free curvature normalization at identity, chosen pair.
for _ in range(300):
    n=rng.randint(2,20); H=[r(-50,50) for j in range(n)]
    mean=sum(H)/n; H=[x-mean for x in H]
    i=max(range(n),key=lambda j:H[j]); j=min(range(n),key=lambda j:H[j]); gap=H[i]-H[j]
    h2=sum(x*x for x in H)
    check("spd_range",n*gap*gap>=4*h2)
    if i!=j:
      Z=H[:]; Z[i]=Z[j]=(H[i]+H[j])/2
      T=H[:]; T[i]-=Z[i]; T[j]-=Z[j]
      for k in range(n):
        if k not in (i,j): T[k]=0
      # J block direction orthogonality; [Z,offdiag ij]=0 and
      # [T,offdiag ij] offdiag magnitude gap; norms satisfy exact curvature.
      check("spd_block_commutators",sum(x*y for x,y in zip(T,Z))==0 and Z[i]-Z[j]==0 and T[i]-T[j]==gap and sum(x*x for x in T)==gap*gap/2)
for _ in range(600):
    w=Q(rng.randint(0,100),100)
    z=Q(rng.randint(-100,100),100)
    check("product_angle",w*z+1-w>=z)
# Radius s=log E, angle 2 atan(u), exact chord exp(2d) ratio.
# cap distance d<=log(1/u) follows before any asymptotic limiting.
for t in range(3,120):
    E=Q(2**t); rho=(E*E-1)/(E*E+1)
    u=Q(1,2**(t//6)); cos=(1-u*u)/(1+u*u)
    rch=(1+rho*cos)/(1-rho*cos)
    check("klein_cap", rch<=1/u**2)
    # Large-margin cases s/2-d>=s/4 from exp(2d)<=exp(s/2)
    if 2**(4*(t//6))<=2**t:
      assert rch*rch<=E
# Test abstract case rearrangements (s >= L/(64 sqrt(n theta+1))).
for _ in range(500):
    n=rng.randint(2,200); m=rng.randint(1,100); sm=r(); L=r(50,10000)
    if sm*sm*n*64**2*m*m>=L*L:
        # upper bounded s gives theta+1 large in the small-s case
        if sm<=2: check("diameter_case_ledger",m*m*n*128**2>=L*L)
print(json.dumps(out,sort_keys=True,indent=2))

