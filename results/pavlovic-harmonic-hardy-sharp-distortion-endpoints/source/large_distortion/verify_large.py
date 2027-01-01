"""Exact rational scalar algebra controls for the supplementary endpoint proof."""
from fractions import Fraction as Q
import itertools,json
count={}
def check(ok,key):
    assert ok,key
    count[key]=count.get(key,0)+1
class C:
    __slots__=("r","i")
    def __init__(s,r=0,i=0): s.r,s.i=Q(r),Q(i)
    def __add__(a,b):
        if not isinstance(b,C): b=C(b)
        return C(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a):return C(-a.r,-a.i)
    def __sub__(a,b): return a+(-b if isinstance(b,C) else C(-b))
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,C):b=C(b)
        return C(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def conj(a):return C(a.r,-a.i)
    def n2(a):return a.r*a.r+a.i*a.i
    def __truediv__(a,b):
        if not isinstance(b,C):b=C(b)
        return a*b.conj()*C(1/b.n2())
    def __pow__(a,n):
        if n<0:return C(1)/(a**(-n))
        r=C(1)
        for _ in range(n):r=r*a
        return r
    def __eq__(a,b):
        if not isinstance(b,C):b=C(b)
        return a.r==b.r and a.i==b.i
I=C(0,1)
a=Q(1,1024);c=a**3/100;mu=c*a/4
p0=-(2+c)-2*a*(1+c+mu)
p1=(2+c)*a*a-c+2*a*(1-c-2*mu)
p2=c*a*a-2*a*mu
P=lambda x:p0+p1*x+p2*x*x
check(-3<=p0<0 and p1>=3*a/2 and p2>0,"explicit_polynomial_coefficients")
check(P(31**2)<0<P(33**2),"explicit_positive_root_bracket")
check(1+1024**2<2**21 and 1+33**2<2**11,"log_bounds_powers")
check(sum(Q(7,10)**i/[1,1,2,6][i] for i in range(4))>2,"log2_bound_series")
check(Q(33,50)-Q(147,310)-c*1024**2/(2*31)>0,"explicit_Y_gap_lower")
check(p0+(p1-a)*512**2>0,"explicit_P_interval_lower")
check(Q(512,33)>15,"explicit_lambda_interval")
check(Q(512*14,32)>24 and 3*11*Q(7,10)<24,"explicit_X_gap_separation")
for s in [Q(n,d) for n in range(1,21) for d in range(1,11)]:
    z=I*s
    g=(1+z)**-2+c*(1+z)**-1+mu
    h=g/(1+a*z)**2
    exactp=Q(s)*P(s*s)/((1+s*s)**2*(1+a*a*s*s)**2)
    check(h.i==exactp,"literal_boundary_imaginary_polynomial")
    check(g.i<0 and (z/(1+a*z)**2).r>0,"literal_boundary_ratio")
    for l in [Q(1,33),Q(1,32),Q(1,31),Q(2,7)]:
        for sign in [-1,1]:
            zz=z*sign
            gg=(1+zz)**-2+c*(1+zz)**-1+mu
            hh=gg/(1+a*zz)**2
            H=zz**2*(1+I*l*zz)*hh
            G=zz*(1+I*l*zz)*gg
            dH=I*sign*H
            dG=I*sign*G
            check(dH.r==s*s*(1-sign*l*s)*h.i,"literal_boundary_X_derivative")
            check(dG.i==-sign*s*(1-sign*l*s)*g.i,"literal_boundary_Y_derivative")
    # coefficients in the infinity expansion of derivative, in Q(i)
    for l in [Q(1,33),Q(1,31)]:
        hlead=I*l*mu/(C(a*a));hnext=(mu+I*l*(c-2*mu/a))/C(a*a)
        glead=I*l*mu;gnext=mu+I*l*c
        check(hlead.i>0 and hnext.i>0 and glead.i>0 and gnext.i>0,"literal_infinity_reinforcing_signs")
# Young inequalities and Hessian control: exact rational unit-circle coordinates.
for t in [Q(n,d) for n in range(-10,11) for d in [1,3,7]]:
    x=(1-t*t)/(1+t*t); y=2*t/(1+t*t)
    check(x*x+y*y==1,"rational_unit_frame")
    for r in [Q(0),Q(1,3),Q(1),Q(2),Q(7),Q(40)]:
        for m in {max(Q(1),r),r+1,(max(Q(1),r)+r+1)/2}:
            for delta,w,kappa in itertools.product([Q(-2),Q(-1,3),Q(0),Q(1,4),Q(2)],repeat=3):
                B=x*x+m*y*y
                lhs=(1+delta)*B+w*(1-m)*x*y+kappa*r*y
                rhs=Q(1,4)-(1+r)*(delta*delta+w*w+kappa*kappa)
                check(lhs>=rhs,"hyperbolic_transport_exact_inequality")
# Alternate phase sum: integer ordered list represents arbitrary monotone
# rational phase values, strictly symbolic endpoints 0 and T.
for T in range(2,9):
    for vals in itertools.combinations_with_replacement(range(T+1),6):
        decreasing=[T]*2+list(reversed(vals))+[0]*2
        # indices -4..5, with n<0 normalization by T
        seq={n:decreasing[n+4] for n in range(-4,6)}
        S=sum((-1 if n%2 else 1)*(seq[n]-(T if n<0 else 0)) for n in seq)
        check(0<=S<=T,"alternating_phase_bound")
        check(abs(T-2*S)<=T,"ratio_phase_bound")
# Reindex regularization: treat a formal set of ell(w-nL) as independent
# integer labels and baseline w-nL+b as exact linear expression.
for L in range(1,19):
    for w in range(-5,6):
        for b in range(-3,4):
            # exact saturated formal tails: zero to right, linear to left.
            ell=lambda n: w-n*L+b if n<=-4 else (3*n*n+2*n-1 if n<=3 else 0)
            def sign(n):return -1 if n%2 else 1
            base=lambda n: w-n*L+b
            SS=sum(sign(n)*(ell(n)-(base(n) if n<0 else 0)) for n in range(-10,11))
            shift=sum(sign(n)*(ell(n-1)-(base(n-1) if n<0 else 0)) for n in range(-10,11))
            check(shift==-SS+w+L+b,"literal_reindex_regularization")
            tau=Q(7,8)
            R=tau*w/2-tau*SS+tau*(Q(L,4)+Q(b,2))
            Rp=tau*(w+L)/2-tau*shift+tau*(Q(L,4)+Q(b,2))
            check(Rp==-R,"literal_ratio_antiperiod")
print(json.dumps({"scope":"exact scalar rational identities, explicit parameter certification; no sampled geometric or numerical claim","counts":count,"total":sum(count.values())},sort_keys=True,indent=2))
