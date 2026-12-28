#!/usr/bin/env python3
"""Literal deterministic physical Gauss–Southwell trajectories in Q.
The true nonlinear conjugate objective is enclosed by exact rational intervals."""
from fractions import Fraction as Q
import contextlib, io, runpy, random, json
from collections import Counter
with contextlib.redirect_stdout(io.StringIO()):
    base=runpy.run_path("verify.py")
dot=base["dot"];sq=base["sq"];add=base["add"];sub=base["sub"]
mul=base["mul"];mv=base["mv"];proj=base["proj"];power=base["power"]
phi=base["phi"];gradphi=base["gradphi"];eye=base["eye"]
C=Counter()
def ck(key,b):
    if not b: raise AssertionError(key)
    C[key]+=1
def kp(x,c,p):return 3*x+p*c*power(x,p-1)
def k(x,c,p):return Q(3,2)*x*x+c*abs(x)**p
eta=Q(1,2**60)
def inv(z,c,p):
    # Fixed dyadic absolute bracket irrespective of prior iterate denominator.
    bound=1
    while 3*bound<abs(z):bound*=2
    lo,hi=Q(-bound),Q(bound)
    while hi-lo>eta:
        mid=(lo+hi)/2
        if kp(mid,c,p)>z:hi=mid
        else:lo=mid
    ck("actual_inverse_bracket",kp(lo,c,p)<=z<=kp(hi,c,p) and hi-lo<=eta)
    return (lo+hi)/2
def Gint(z,xt,U,x0,cs,p):
    base=sq(U)-2*dot(x0,z)
    lo=base;hi=base
    for zi,xi,c in zip(z,xt,cs):
        val=zi*xi-k(xi,c,p)
        # 3-strong convex k: true k* lies in [val,val+(z-k'(x))²/6].
        lo+=2*val
        hi+=2*val+(zi-kp(xi,c,p))**2/3
    return lo,hi
def residual(U,xt,x0):return mul(sub(add(U,xt),x0),Q(2))
rng=random.Random(1408)
for p in (2,3,4,5,6,9):
  for case in range(10):
    n=2+case%4
    cs=[Q(1,rng.randint(1,7)) for _ in range(n)]
    xs=[Q(rng.randint(-6,6),8) for _ in range(n)]
    if not any(xs):xs[0]=Q(1,2)
    ys=gradphi(xs,cs,p)
    P=proj([ys]+[[Q(rng.randint(-3,3)) for i in range(n)] for j in range(case%(n-1))],n)
    x0=mv(P,xs); a=sub(ys,xs)
    Ga=sq(x0)-2*phi(xs,cs,p)
    ck("known_true_optimum_scaled",phi(xs,cs,p)<=4*n)
    U=[Q(0)]*n; z=[Q(0)]*n; xt=[Q(0)]*n
    init=Gint(z,xt,U,x0,cs,p)
    ck("actual_initial_gap",init==(0,0) and -Ga<=8*n)
    for it in range(18):
      r=residual(U,xt,x0)
      Glo,Ghi=Gint(z,xt,U,x0,cs,p)
      ck("actual_objective_interval_sublevel",Glo<=Ghi and Ghi>=Ga and Glo<=0)
      M=max(map(abs,r)); i=min(j for j in range(n) if abs(r[j])==M)
      if M<=4*eta:break
      # verify reverse-segment curvature inequality using conservative rational
      # denominator s_i (alpha<=1) and interval-certified true gradient.
      d=sub(z,a); ss=[1+abs(zj)+abs(aj) for zj,aj in zip(z,a)]
      mu=Q(1,4*p*p)
      cut=dot(r,d)-2*eta*sum(map(abs,d))-(Ghi-Ga)
      bend=mu/2*sum(di*di/si for di,si in zip(d,ss))
      ck("actual_reverse_curvature",cut>=bend)
      lowerM=M-2*eta
      ck("actual_gap_max_coordinate",Ghi-Ga<=sum(ss)*lowerM**2/(2*mu))
      delta=-r[i]/6
      zn=list(z);zn[i]+=delta
      Un=[U[j]+((1 if j==i else 0)-P[j][i])*delta for j in range(n)]
      ck("actual_single_column_update",Un==sub(zn,mv(P,zn)))
      xx=list(xt);xx[i]=inv(zn[i],cs[i],p)
      lo,hi=Gint(zn,xx,Un,x0,cs,p)
      # Exact intervals prove the true decrease, not a floating test.
      ck("strict_actual_greedy_descent",hi<=Glo-M*M/48)
      ck("literal_GS_coordinate_only",all(zn[j]==z[j] for j in range(n) if j!=i))
      ck("actual_bisection_only_changed",all(xx[j]==xt[j] for j in range(n) if j!=i))
      z,U,xt=zn,Un,xx
      xf=add(sub(xt,mv(P,xt)),x0)
      ck("literal_affine_recovery",mv(P,xf)==x0)
    # final actual dual rowspace certificate as a feasible lower witness.
    xhat=add(sub(xt,mv(P,xt)),x0)
    w=mv(P,[power(t,p-1) for t in xhat])
    ck("actual_dual_rowspace",mv(P,w)==w and dot(x0,w)==dot(xhat,w))
    ck("actual_primal_feasible",mv(P,xhat)==x0)
# Separate exact near-zero clamp and worst permitted residual sign margins.
for a in range(-20,21):
  for b in (-2,-1,0,1,2):
    rr=a*eta; rhat=(a+b)*eta
    if abs(rhat)<=4*eta:
      ck("literal_stop_error",abs(rr)<=6*eta)
    else:
      ck("literal_approx_sign",rr*rhat>=rhat*rhat/2)
      ck("literal_approx_smooth_debit", rr*(-rhat/6)+Q(3,2)*(rhat/6)**2<=-rhat*rhat/24)
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
