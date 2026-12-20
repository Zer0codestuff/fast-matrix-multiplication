"""C815: exact exceptional coefficient check for B=0."""
import sympy as s
k=s.symbols('k'); ext=s.I*s.sqrt(3); a=(ext-3)/6; J=-ext/3
for rot in (0,1):
    G=2*k-1 if rot==0 else -k-1;xi=1-(3 if rot==0 else -3)*k
    K=(xi-1)/xi; L=(3 if rot==0 else 6)*k
    # sign + would require B's q+p zero, fixing G=k and hence N²Z=0.
    p=k-1 if rot==0 else -2*k-1; q=2*k; J0=p+q
    S=-6*k/(k+G); j=-108*k/(k+G)
    R=s.factor(s.fraction(s.factor(2*k*L+(1+p)*K*(k-G)))[0],extension=ext)
    for sd in (1,-1):
        d=sd*ext/2;r=2*d*S;Z=-4*d*S/(K*J0);N=(1+r-Z)/(a+1)
        P=s.fraction(s.factor(J*N*N*Z+j+54))[0]
        gg=s.gcd(P,R,extension=ext)
        f=s.Poly(gg,k,extension=ext)
        while f.degree()>0 and f.eval(0)==0:f=f.exquo(s.Poly(k,k,extension=ext))
        assert f.degree()==0,(rot,sd,gg)
        print(rot,sd,gg,flush=True)
