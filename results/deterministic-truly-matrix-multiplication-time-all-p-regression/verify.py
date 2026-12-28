#!/usr/bin/env python3
"""Exact rational controls of the physical convex reflection and residual algorithm."""
from fractions import Fraction as Q
import json, random
from collections import Counter
C=Counter()
def ck(key, test):
    assert test, key
    C[key]+=1
def dot(x,y): return sum((a*b for a,b in zip(x,y)),Q(0))
def sq(x): return dot(x,x)
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def mul(a,t): return [t*x for x in a]
def mv(A,x): return [dot(row,x) for row in A]
def tr(A): return [list(z) for z in zip(*A)]
def mm(A,B): return [[dot(a,b) for b in tr(B)] for a in A]
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def outer(a,b): return [[x*y for y in b] for x in a]
def proj(vectors,n):
    bank=[]
    for u in vectors:
        u=list(u)
        for v in bank: u=sub(u,mul(v,dot(u,v)/sq(v)))
        if sq(u): bank.append(u)
    return [[sum((v[i]*v[j]/sq(v) for v in bank),Q(0)) for j in range(n)] for i in range(n)]
def power(t,k): return (1 if t>=0 else -1)*abs(t)**k
def phi(x,cs,p): return sum((2*t*t+c*abs(t)**p for t,c in zip(x,cs)),Q(0))
def gradphi(x,cs,p): return [4*t+p*c*power(t,p-1) for t,c in zip(x,cs)]
def kstar(z,x,cs,p):
    ck("literal_inverse_pair",z==[3*t+p*c*power(t,p-1) for t,c in zip(x,cs)])
    return dot(z,x)-phi(x,cs,p)+sq(x)/2
def gv(z,x,P,x0,cs,p):
    return sq(sub(z,mv(P,z)))+2*kstar(z,x,cs,p)-2*dot(x0,z)
def rv(z,x,P,x0): return mul(sub(add(sub(z,mv(P,z)),x),x0),Q(2))
def chi2(z):return z*z/2
def cp2(z):return z
def chi3(z):
    # z is a signed perfect-square minus 1, check literal exact root
    from math import isqrt
    t=1+abs(z); a=isqrt(t.numerator); b=isqrt(t.denominator)
    assert a*a==t.numerator and b*b==t.denominator
    w=Q(a,b)
    return Q(4,3)*(w**3-1)-2*abs(z)
def cp3(z):
    from math import isqrt
    t=1+abs(z); a=isqrt(t.numerator); b=isqrt(t.denominator)
    assert a*a==t.numerator and b*b==t.denominator
    return (1 if z>=0 else -1)*2*(Q(a,b)-1)
def bdiff(a,z,znew,chi,cp):
    # exact difference D(a,znew)-D(a,z); chi(a) cancels.
    return -chi(znew)+chi(z)-cp(znew)*(a-znew)+cp(z)*(a-z)
rng=random.Random(1359)
for p in (2,3,4,5,6,9):
  for case in range(24):
    n=2+case%6
    cs=[Q(1,rng.randint(1,11)) for _ in range(n)]
    xs=[Q(rng.randint(-6,6),rng.randint(2,7)) for _ in range(n)]
    if not any(xs):xs[0]=Q(1,2)
    ys=gradphi(xs,cs,p)
    P=proj([ys]+[[Q(rng.randint(-4,4)) for i in range(n)] for _ in range(case%(n-1))],n)
    X0=mv(P,xs); z=sub(ys,xs)
    ck("physical_projector",mm(P,P)==P and P==tr(P))
    ck("actual_affine_optimum",mv(P,xs)==X0 and mv(P,ys)==ys)
    ck("root_gradient",rv(z,xs,P,X0)==[0]*n)
    ck("exact_initial_gap",gv(z,xs,P,X0,cs,p)==sq(X0)-2*phi(xs,cs,p))
    xt=[Q(rng.randint(-9,9),rng.randint(2,9)) for _ in range(n)]
    zt=sub(gradphi(xt,cs,p),xt)
    G=gv(zt,xt,P,X0,cs,p); R=rv(zt,xt,P,X0)
    Ga=gv(z,xs,P,X0,cs,p); gap=G-Ga
    ck("global_convexity_actual",gap>=0 and dot(R,sub(zt,z))>=gap)
    ck("cocoercive_actual",3*dot(R,sub(zt,z))>=sq(R))
    ck("smooth_gradient_gap",sq(R)<=6*gap)
    rep=add(sub(xt,mv(P,xt)),X0)
    ck("physical_feasible_repair",mv(P,rep)==X0 and sq(sub(rep,xs))<=sq(sub(xt,xs)))
    for i in range(n):
      val=Q(2)/(3+p*(p-1)*cs[i]*abs(xt[i])**(p-2))
      # compare against mu_p / (1+|z|)^((p-2)/(p-1)) with rational powers
      mu=Q(1,4*p*p)
      ck("curvature_guard", (val/mu)**(p-1)*(1+abs(zt[i]))**(p-2)>=1)
    if p==2:
      h=Q(1,128); W=n
      dsum=Q(0); act=Q(0)
      for i in range(n):
        zn=list(zt); zn[i]-=h*R[i]
        xn=[t/(3+2*c) for t,c in zip(zn,cs)]
        ck("literal_p2_mirror_root",cp2(zn[i])==cp2(zt[i])-h*R[i])
        ck("actual_mirror_convex_descent",gv(zn,xn,P,X0,cs,p)<=G)
        D=bdiff(z[i],zt[i],zn[i],chi2,cp2)
        ck("actual_mirror_dual_debit",D<=-h*R[i]*(zt[i]-z[i])+h*h*R[i]**2/2)
        dsum+=D;act+=sq(sub(zn,z))/2
      ck("actual_expected_p2",act/W<=sq(sub(zt,z))/2 and dsum<=0)
# Exact nonquadratic p=3 mirror steps at conic parameter values, with
# genuine nonconstant residual weights; x(l) solves 1+3x+3c*x^2=(1+l*x)^2.
for c in (Q(1,4),Q(1,3),Q(1,5),Q(1,12)):
  for l in (Q(9,8),Q(5,4),Q(11,8),Q(23,16)):
    def xp(t): return (3-2*t)/(t*t-3*c)
    if l*l<=3*c: continue
    x=xp(l); z=3*x+3*c*x*x
    if x<=0:continue
    a0=1+l*x
    ck("rational_mirror_conic",1+z==a0*a0)
    for ds in (Q(1,8),Q(1,13),Q(1,37)):
      Wroot=a0+ds; r=Wroot**2-(1+z)
      X0=x-r/2
      P=[[Q(1)]]; Cb=[c]
      aa=3*X0+3*c*power(X0,2)
      ck("actual_nonquadratic_gradient",rv([z],[x],P,[X0])==[r])
      # Move very slightly down the conic to get an EXACT MIRROR step,
      # with h recovered from the identity. Same curvatures, literal w.
      for exp in (20,24,28):
        xx=xp(l+Q(1,2**exp)); zz=3*xx+3*c*xx*xx
        if not (0<zz<z):continue
        h=(cp3(z)-cp3(zz))*Wroot/r
        ck("actual_nonquadratic_small_h",0<h<=Q(1,96))
        ck("actual_nonquadratic_dual_step",cp3(zz)==cp3(z)-h*r/Wroot)
        ck("actual_nonquadratic_primal_guard",z-zz<=h*r)
        ck("actual_nonquadratic_true_descent",gv([zz],[xx],P,[X0],Cb,3)<=gv([z],[x],P,[X0],Cb,3))
        D=bdiff(aa,z,zz,chi3,cp3)
        ck("actual_nonquadratic_dual_debit",D<=-h*r*(z-aa)/Wroot+h*h*r*r/(2*Wroot))
# Actual dual p<2 primal mapping and exact projected repair. Integer q makes
# all candidate primal coordinates rational, without invoking nonrational norms.
for q in (3,4,5,6,8):
  for case in range(32):
    n=3+case%5
    u=[Q(rng.randint(-7,7),rng.randint(1,6)) for _ in range(n)]
    if not any(u):u[0]=1
    J=sum(abs(t)**q for t in u)
    xstar=mul([power(t,q-1) for t in u],1/J)
    P=proj([u]+[[Q(rng.randint(-5,5)) for _ in range(n)] for __ in range(1+case%(n-1))],n)
    x0=mv(P,xstar)
    ck("dual_affine_constraint",mv(P,u)==u and dot(x0,u)==1)
    ck("dual_actual_primal_KKT",mv(P,[power(t,q-1) for t in u])==mul(x0,J))
    ck("dual_Holder_equality",dot(xstar,u)==1)
    v=mv(P,[Q(rng.randint(-5,5)) for _ in range(n)])
    v=sub(v,mul(x0,dot(x0,v)/sq(x0)))
    eps=Q(1,100)
    uh=add(u,mul(v,eps))
    ck("actual_perturbed_dual_feasible",mv(P,uh)==uh and dot(x0,uh)==1)
    Jh=sum(abs(t)**q for t in uh)
    ck("actual_dual_optimality",Jh>=J)
    xh=mul([power(t,q-1) for t in uh],1/Jh)
    xf=add(sub(xh,mv(P,xh)),x0)
    ck("dual_literal_primal_repair",mv(P,xf)==x0 and sq(sub(xf,xstar))<=sq(sub(xh,xstar)))
# Scalar Taylor and exact scaling ledgers on integer powers (arbitrary signs).
for p in range(2,10):
  ap=Q(p*(p-1),128*4**(p-2))
  bp=Q(p*(p-1)*2**(p-2))
  for k in range(96):
    x=Q(rng.randint(-12,12),rng.randint(1,5))
    d=Q(rng.randint(-10,10),rng.randint(1,7))
    g=p*power(x,p-1); W=abs(x)**(p-2)*d*d+abs(d)**p
    rem=abs(x-d)**p-abs(x)**p+g*d
    ck("actual_Taylor_two_sided",ap*W<=rem<=bp*W)
    lam=min(Q(1),ap/bp)/2
    Wl=abs(x)**(p-2)*(lam*d)**2+abs(lam*d)**p
    ck("actual_smoothed_scaling",Wl<=lam*lam*W)
    ck("actual_refinement_descent",abs(x)**p-abs(x-lam*d)**p>=lam*(g*d-ap*W))
    s=Q(rng.randint(1,5),rng.randint(1,5)); y=d/s
    ck("actual_guessed_range_normalization",W==s**p*(abs(x/s)**(p-2)*y*y+abs(y)**p))
# exact coordinate floor transform from (1).
for p in range(2,9):
  for _ in range(48):
    n=4
    s=[Q(rng.randint(1,8)) for i in range(n)]
    v=[Q(rng.randint(-4,4),8) for i in range(n)]
    rr=[t*t-1 for t in s]; cs=[t**(-p) for t in s]; x=[s[i]*v[i] for i in range(n)]
    old=sum((rr[i]*v[i]**2+abs(v[i])**p for i in range(n)),Q(0))
    val=phi(x,cs,p)
    ck("literal_floor_identity",val==sum((2*(1+rr[i])*v[i]**2+abs(v[i])**p for i in range(n)),Q(0)))
    ck("literal_floor_envelope",old<=val<=2*old+2*sq(v))
    if old<=n:ck("promise_floor",val<=4*n)
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
