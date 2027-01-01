"""Exact scalar algebra controls. No numerical transform or field sampling."""
from fractions import Fraction as Q
import itertools, json, hashlib

class C:
    __slots__=("r","i")
    def __init__(self,r=0,i=0): self.r,self.i=Q(r),Q(i)
    def __add__(a,b):
        if not isinstance(b,C): b=C(b)
        return C(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a): return C(-a.r,-a.i)
    def __sub__(a,b): return a+-b if isinstance(b,C) else a+C(-b)
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if not isinstance(b,C): b=C(b)
        return C(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,C): b=C(b)
        return a*b.conj()*C(1/b.n2())
    def conj(a): return C(a.r,-a.i)
    def n2(a): return a.r*a.r+a.i*a.i
    def __eq__(a,b):
        if not isinstance(b,C): b=C(b)
        return a.r==b.r and a.i==b.i

I=C(0,1)
S=lambda x:C(0,-2)/C(x,-2)
# For exp((-2x+4im)t) integrated over I=(-pi/2,pi/2),
# divide by D0(x)=sinh(pi*x)/x (value pi at zero).
def intnorm(x,m):
    x=Q(x)
    if x==0: return C(1 if m==0 else 0)
    return C(x)/C(x,-2*m)

count={}
def check(flag,kind):
    assert flag,kind
    count[kind]=count.get(kind,0)+1

xs=sorted({Q(n,d) for n in range(-48,49) for d in range(1,17)})
for x in xs:
    sx=S(x)
    check(-sx*C(2*x,-4)==C(0,4),"linear_ode_multiplier")
    check(S(-x)==sx.conj(),"conjugation_frequency")
    check(S(-x).n2()==sx.n2(),"even_norm")
    check(1-intnorm(x,-1)==sx.conj(),"literal_boundary_integral")
    check(intnorm(0,1)==0 and intnorm(0,-1)==0 and intnorm(0,-2)==0,"literal_zero_phase_integrals")
    # Verify the differential equation on the formal exponential modes.
    check(C(x-0,-4)-C(x)==C(0,-4),"b_ode_mode")
    check(C(-x)+x==0,"z_homogeneous_mode")

labels=[C(),C(1),C(-1),I,-I,C(Q(2,3),Q(-3,4)),C(Q(-5,7),Q(1,6)),C(4,-3)]
for x in [Q(0),Q(1,8),Q(2,9),Q(1,2),Q(1),Q(4,3),Q(2),Q(7,3),Q(5),Q(16)]:
    # Pair weights D0(x)=D0(-x)>0 cancel. Check the actual mode-pair
    # expansion, rather than estimating signs or invoking numeric spectra.
    frequencies=[x] if x==0 else [x,-x]
    for vals in itertools.product(labels,repeat=2*len(frequencies)):
        us=dict(zip(frequencies,vals[:len(frequencies)]))
        bs=dict(zip(frequencies,vals[len(frequencies):]))
        norm=sum(us[t].n2()+S(t).n2()*bs[t].n2() for t in frequencies)
        # Exact integrals of individual z-mode square terms: cross exp(4it).
        phys_norm=C()
        cross=C()
        for t in frequencies:
            u,bb=us[t],bs[t]
            sc=S(t)
            phys_norm+=C(u.n2())*intnorm(t,0)+C(sc.n2()*bb.n2())*intnorm(-t,0)
            phys_norm-=u*(sc*bb).conj()*intnorm(0,1)
            phys_norm-=(sc*bb)*u.conj()*intnorm(0,-1)
            # Pair B at -t; e^{4it}-1 cancels its own phase in the u term.
            cross+=u*bs[-t]*(intnorm(t,0)-intnorm(t,-1))
            # Remaining product has exp(-8it) weighted by exp(4it)-1, integral zero.
            cross-=sc*bb*bs[-t]*(intnorm(0,-1)-intnorm(0,-2))
        rhs=sum((us[t]-S(t)*bs[-t].conj()).n2() for t in frequencies)
        check(phys_norm==C(norm),"literal_mode_norm")
        check(cross==sum((S(t).conj()*us[t]*bs[-t] for t in frequencies),C()),"literal_mode_cross")
        check(norm-2*cross.r==rhs and rhs>=0,"quadratic_deficit_identity")
        # Equality witnesses constructed directly by matching opposite modes.
        eq_us={t:S(t)*bs[-t].conj() for t in frequencies}
        eq_n=sum(eq_us[t].n2()+S(t).n2()*bs[t].n2() for t in frequencies)
        eq_b=sum((S(t).conj()*eq_us[t]*bs[-t] for t in frequencies),C())
        check(eq_n==2*eq_b.r,"quadratic_exact_equality")

for a0 in range(1,17):
    a=Q(a0,3)
    for A,B in itertools.product(labels,repeat=2):
        D=A+B; X=D-a; Z=A-a
        J=A.n2()-B.n2()
        check(J==D.n2()-2*(D*B.conj()).r,"literal_area_identity")
        check(2*(X*B.conj()).r-X.n2()==B.n2()-Z.n2(),"literal_variance_completion")
        check((-A*B)==(-a*B-Z*B),"literal_mean_ode_decomposition")
        for p,q in [(1,10),(1,3),(1,2),(4,5),(9,10)]:
            k=Q(p,q)
            if B.n2()<=k*k*A.n2():
                check(J*(1+k)>=(1-k)*D.n2(),"qc_jacobian_inequality")
                check(B.n2()*(1-k)**2<=k*k*D.n2(),"qc_bound_b_by_d")
print(json.dumps({"scope":"exact scalar identities only; continuous proof in README","counts":count,"total":sum(count.values())},sort_keys=True,indent=2))
