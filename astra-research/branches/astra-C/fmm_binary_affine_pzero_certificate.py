"""C812: four univariate exact gcds at p=u_b v_c=0."""
import sympy as s
I=s.I; ext=I*s.sqrt(3); a=(-3+ext)/6; cd=-2*a-1;R=s.Rational; v=s.symbols('s')
K0s=[R(1),R(-1,2)]; xis=[R(-2),R(-1,2)]
for rot,(k,xi) in enumerate(zip(K0s,xis)):
    K=(xi-1)/xi; L=(3 if rot==0 else 6)*k
    for sd in (-1,1):
        D=sd*ext/2;r=-6*D
        p=v*v+(K+L)*v-K*r
        Z=-v*v/(k*K*K); N=(1+r-Z)/(a+1)
        row=s.expand(-cd*N*N*(Z+a*N)/2 - Z*(1-r-4*k/(xi*xi)))
        assert s.gcd(row,p,extension=ext)==1
        print(rot,sd,"gcd 1",flush=True)
