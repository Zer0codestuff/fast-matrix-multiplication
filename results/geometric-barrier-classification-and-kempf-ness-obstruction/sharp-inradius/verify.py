#!/usr/bin/env python3
from fractions import Fraction as Q
import random,json,math
rng=random.Random(23122520)
out={k:0 for k in ("gradient_budget","ricci_transverse_budget","midpoint_hessian_budget","tangent_dikin_contradiction","omega_lower","initial_boundary_slope","dyadic_growth_ledger","rational_hyperbolic_tangent")}
def r(a=1,b=100):return Q(rng.randint(a,b),rng.randint(1,20))
def chk(k,e):
    assert e,k
    out[k]+=1
for _ in range(600):
    K=r(); k=K*Q(rng.randint(1,100),100)
    C=1+K+1/K # arbitrary conservative positive constant
    H=max(2*C+2,384*C/k,Q(2))
    eps=min(1/(1024*H),k*k/(128*K*K*C*H))
    g=r(1,1000); q=eps*min(g,Q(1))
    ell2=q*H/(C*(g+q))
    y2=4*C*q*H*(g+q)
    chk("gradient_budget",0<ell2<=1 and y2<=(k*g/(4*K))**2 and H*q<=Q(1,1024))
    # Rational negative Jacobi operator J=-k I- vv^T, with trace of perturb <=K-k.
    v=[r()/100 for j in range(3)]
    normv2=sum(x*x for x in v)
    if normv2>K-k: v=[Q(0)]*3
    # radial direction coordinate 0; tangential y norm bounded as proven.
    y=[k*g/(8*K),k*g/(8*K)]
    ysq=sum(x*x for x in y)
    assert ysq<=(k*g/(4*K))**2
    grad=[g]+y
    Je=[-k-v[0]*v[0],-v[1]*v[0],-v[2]*v[0]]
    comm=sum(a*b for a,b in zip(grad,Je))
    chk("ricci_transverse_budget",comm<=-k*g/2)
    # e^{-6 sqrt(H q)} >1/2 by Hq<=1/1024, e^{3/16}<2, exact rational
    # upper bound e^x<=1/(1-x) for 0<=x<1.
    z2=36*H*q
    chk("midpoint_hessian_budget",z2<=Q(3,16)**2 and 1/(1-Q(3,16))<2 and k*H*g/12>=32*C*g)
    b=k*H*g/12+r()
    l2=min(Q(1),1/b)
    chk("tangent_dikin_contradiction",b*l2>=min(g,Q(1)) and C*(g+q)*l2<=b*l2/16 and q*H+C*(g+q)*l2 < b*l2/4)
    R=r(10,1000)
    # if initial Hess larger than R^-2, replace local sqrt conservatively;
    # exact integrated Hess lower >= t^2/(2(R+1)^2) on [0,1].
    chk("initial_boundary_slope",1/(2*(R+1)**2)>=1/(8*R**2) if R>=1 else True)

def log_bounds(q,N=60):
    if q<1:
        a,b=log_bounds(1/q,N); return -b,-a
    if q==1:return Q(0),Q(0)
    z=(q-1)/(q+1); p=z; s=Q(0)
    for i in range(N):
        s+=2*p/(2*i+1);p*=z*z
    return s,s+2*p/((2*N+1)*(1-z*z))
for _ in range(150):
    z=Q(rng.randint(1,100),100)
    lo,hi=log_bounds(1+z)
    chk("omega_lower",z-hi>=z*z/4)
# Use power-of-two R and reciprocal exact eps0; no exponential-size iteration.
# Bernoulli block J=ceil(1/eps)>=1+eps J>=2.
H=Q(256); eps=1/(1024*H); J=(eps.denominator+eps.numerator-1)//eps.numerator
for exponent in range(10,81):
    R=1<<exponent
    n=(R//2-1)//int(H); bootstrap=J*(3+2*exponent)
    assert J*eps>=1
    if n>=2*bootstrap:
        rem=n-bootstrap; g=1+eps*rem
        thetalower=g*R/2
        chk("dyadic_growth_ledger",rem>=n/2 and thetalower>=eps*R*R/(32*H))
# Exact hyperbolic law for tangent displacement: cosh(r')=cosh(r)cosh(l).
# Choose rational e^r, e^l, derive cosh products and certify logcosh(l)<=l²/2.
# Parameter r>=log 4>1; unit length via t<=2 (log t<=1).
for _ in range(80):
    u=Q(rng.randint(4,20)); t=Q(rng.randint(10,20),10)
    cr=(u+1/u)/2; sr=(u-1/u)/2; cl=(t+1/t)/2
    assert 2*sr>=cr  # derivative log cosh >=1/2 on all r>=base
    ll,lh=log_bounds(t); lc_lo,lc_hi=log_bounds(cl)
    chk("rational_hyperbolic_tangent",lc_hi<=ll*ll/2 if t>1 else True)
print(json.dumps(out,sort_keys=True,indent=2))

