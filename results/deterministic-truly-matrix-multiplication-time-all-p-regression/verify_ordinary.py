#!/usr/bin/env python3
"""Exact rational interval and physical affine controls for ORDINARY.md.
All noninteger powers in these literal trajectories are enclosed by bisection."""
from fractions import Fraction as Q
import contextlib,io,runpy,random,json,math
from collections import Counter
with contextlib.redirect_stdout(io.StringIO()):
    base=runpy.run_path("verify.py")
dot=base["dot"];sq=base["sq"];add=base["add"];sub=base["sub"]
mul=base["mul"];mv=base["mv"];proj=base["proj"]
C=Counter()
def ck(key,b):
    if not b: raise AssertionError(key)
    C[key]+=1
def power_interval(t,p,e=Q(1,2**80)):
    assert t>=0 and p>=0
    if not p:return Q(1),Q(1)
    if not t:return Q(0),Q(0)
    a,b=p.numerator,p.denominator
    x=t**a
    hi=Q(1)
    while hi**b<x:hi*=2
    lo=Q(0)
    while hi-lo>e:
        mid=(hi+lo)/2
        if mid**b<x:lo=mid
        else:hi=mid
    ck("literal_power_enclosure",lo**b<=x<=hi**b and hi-lo<=e)
    return lo,hi
def signed_power(t,p,e=Q(1,2**80)):
    lo,hi=power_interval(abs(t),p,e)
    return (lo,hi) if t>=0 else (-hi,-lo)
def floor_grid(x,h):return (x//h)*h
def round_grid(x,h):return floor_grid(x+h/2,h)
eta=Q(1,2**48)
root_e=Q(1,2**65)
def kprime_interval(x,c,p):
    lo,hi=signed_power(x,p-1,root_e)
    return 3*x+p*c*lo,3*x+p*c*hi
def inverse(z,c,p):
    bound=Q(1)
    while 3*bound<abs(z):bound*=2
    lo,hi=-bound,bound
    for _ in range(120):
        mid=(lo+hi)/2
        a,b=kprime_interval(mid,c,p)
        if a>z:hi=mid
        elif b<z:lo=mid
        else:
            ck("ambiguous_root_derivative_interval",b-a<=p*c*root_e)
            lo,hi=mid-eta/16,mid+eta/16
            break
        if hi-lo<=eta/4:break
    ret=round_grid((lo+hi)/2,eta/4)
    a,b=kprime_interval(ret-eta,c,p)
    A,B=kprime_interval(ret+eta,c,p)
    ck("literal_dyadic_inverse_enclosure",b<=z<=A and ret%(eta/4)==0)
    return ret
def objective_interval(z,x,U,x0,cs,p):
    base=sq(U)-2*dot(x0,z)
    lo=base;hi=base
    for zi,xi,c in zip(z,x,cs):
        a,b=power_interval(abs(xi),p)
        kl=Q(3,2)*xi*xi+c*a; kh=Q(3,2)*xi*xi+c*b
        gl,gh=kprime_interval(xi,c,p)
        e=max(abs(zi-gl),abs(zi-gh))
        lo+=2*(zi*xi-kh)
        hi+=2*(zi*xi-kl)+e*e/3
    return lo,hi
rng=random.Random(1417)
for p in (Q(5,2),Q(7,3),Q(10,3),Q(13,4)):
  for case in range(5):
    n=2+case%3
    b=p.denominator
    w=[Q(rng.randint(-6,6),8) for _ in range(n)]
    if not any(w):w[0]=Q(1,2)
    xs=[(1 if t>=0 else -1)*abs(t)**b for t in w]
    cs=[Q(1,rng.randint(1,7)) for _ in range(n)]
    # Known exact powers at the constructed optimum, no irrational values.
    ys=[4*x+p*c*(1 if t>=0 else -1)*abs(t)**(p.numerator-b)
        for t,x,c in zip(w,xs,cs)]
    P=proj([ys]+[[Q(rng.randint(-3,3)) for j in range(n)] for _ in range(case%(n-1))],n)
    x0=mv(P,xs); a=sub(ys,xs)
    f=sum(2*x*x+c*abs(t)**p.numerator for x,t,c in zip(xs,w,cs))
    Ga=sq(x0)-2*f
    ck("actual_nonintegral_optimum_gap",Ga<=0 and -Ga<=50*n)
    z=[Q(0)]*n;U=[Q(0)]*n;xt=[Q(0)]*n
    # Common fixed rational denominator plus grid makes heights additive.
    D=1
    for v in x0+[c for row in P for c in row]:D=math.lcm(D,v.denominator)
    den_bound=math.lcm(D,(eta/4).denominator)*6
    for j in range(7):
      R=mul(sub(add(U,xt),x0),Q(2))
      M=max(map(abs,R));i=min(k for k,r in enumerate(R) if abs(r)==M)
      if M<=4*eta:break
      Gl,Gh=objective_interval(z,xt,U,x0,cs,p)
      ck("actual_nonintegral_objective_interval",Gl<=Gh and Gh>=Ga)
      step=-R[i]/6
      zn=list(z);zn[i]+=step
      Un=[u+((1 if k==i else 0)-P[k][i])*step for k,u in enumerate(U)]
      ck("actual_ordinary_column_update",Un==sub(zn,mv(P,zn)))
      xx=list(xt);xx[i]=inverse(zn[i],cs[i],p)
      lo,hi=objective_interval(zn,xx,Un,x0,cs,p)
      ck("actual_ordinary_strict_descent",hi<=Gl-M*M/48)
      ck("actual_denominator_ledger",all(den_bound**(2*j+5)%v.denominator==0 for v in zn+Un+xx))
      z,U,xt=zn,Un,xx
      xf=add(sub(xt,mv(P,xt)),x0)
      ck("actual_ordinary_affine_repair",mv(P,xf)==x0)
# Fixed-coordinate original outer refinement with rational p and dyadic
# gradient, dyadic trial, exact transformed affine feasibility and rounding.
for p in (Q(5,2),Q(7,3),Q(10,3),Q(13,4),Q(3)):
  b=p.denominator
  for case in range(12):
    n=4
    q0=[Q(7,8),Q(1,2),Q(3,8),Q(5,8)]
    x=[t**b for t in q0];x0=[sum(x)/n]*n
    P=proj([[Q(1)]*n],n)
    g=[p*t**(p.numerator-b) for t in q0]
    h=Q(1,2**40)
    gh=[round_grid(gi,h) for gi in g]
    ck("dyadic_actual_gradient",all(abs(aa-bb)<=h for aa,bb in zip(g,gh)))
    d=[Q(1,2**(case+8)),Q(-1,2**(case+8)),Q(0),Q(0)]
    lin=dot(gh,d); assert lin>0
    t=Q(1)
    while t>lin:t/=2
    d=mul(d,t/lin)
    ck("literal_guessed_linear_equality",dot(gh,d)==t and sum(d)==0)
    target=4*t/n
    # outward dyadic scale in [target^(1/p),2*target^(1/p)]
    s=Q(1)
    while s**p.numerator<target**p.denominator:s*=2
    while (s/2)**p.numerator>=target**p.denominator:s/=2
    ck("outward_residual_scale",s**p.numerator>=target**p.denominator and (s/2)**p.numerator<target**p.denominator)
    v=mul(d,1/s)
    ck("ordinary_normalized_actual_affine",sum(v)==0 and dot(gh,v)==t/s)
    sl=[];cl=[];rl=[];rh=[]
    vlo=vhi=Q(0);wlo=whi=Q(0);philo=phihi=Q(0)
    for xi,di,vi in zip(x,d,v):
      a,bh=power_interval(abs(xi/s),p-2)
      rr=round_grid(bh,h)+h
      ck("actual_coefficient_upper_guard",a<=bh<=rr<=a+1)
      si=Q(1)
      while si*si<1+rr:si*=2
      ck("actual_dyadic_coordinate_scale",1+rr<=si*si<=4*(1+rr))
      clo,chi=power_interval(1/si,p)
      c=floor_grid(clo,Q(1,2**65))
      ck("actual_dyadic_power_coefficient",0<c<=clo<=chi<=2*c)
      left,right=power_interval(abs(vi),p)
      vlo+=a*vi*vi+left;vhi+=bh*vi*vi+right
      pl,ph=power_interval(abs(si*vi),p)
      philo+=2*si*si*vi*vi+c*pl;phihi+=2*si*si*vi*vi+c*ph
      a2,b2=power_interval(abs(xi),p-2)
      l2,r2=power_interval(abs(di),p)
      wlo+=a2*di*di+l2;whi+=b2*di*di+r2
    ck("actual_normalized_floor_lower",2*philo>=vhi)
    ck("actual_normalized_floor_upper",phihi<=8*vhi+16*sq(v))
    splo,sphi=power_interval(s,p)
    ck("actual_exact_homogeneity_intersection",max(wlo,vlo*splo)<=min(whi,vhi*sphi))
    z=add(x,mul(d,Q(-1,32)))
    zhat=[round_grid(zi,h) for zi in z]
    repaired=add(x0,sub(zhat,mv(P,zhat)))
    ck("actual_fixed_affine_reset",mv(P,repaired)==x0 and sq(sub(repaired,z))<=n*h*h/4)
    # Exact denominators after reset are controlled by original fixed P/grid.
    DD=math.lcm(h.denominator,*[a.denominator for a in x0],*[a.denominator for row in P for a in row])
    ck("actual_outer_height_reset",all(DD**2%a.denominator==0 for a in repaired))
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
