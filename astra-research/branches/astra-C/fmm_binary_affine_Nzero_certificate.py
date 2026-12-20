"""Small exact field check for the final C810 N=0 marginal cells."""
import sympy as s
k=s.symbols('k'); ext=s.I*s.sqrt(3); D=ext/2
for rot in (0,1):
    g=2*k-1 if rot==0 else -k-1
    L=(3 if rot==0 else 6)*k
    xi=1-(3 if rot==0 else -3)*k
    for sign in (1,-1):
        p=((2 if rot==0 else -1)+sign)*k-1;q=-2*sign*k
        for support in ('U=0','V=0'):
            r=6*sign*D if support=='U=0' else -6*D
            B=(p+q)*r+6*D*(1-sign)*k
            a=s.expand(B*(1+g-k)-L*(g-k))
            b=s.expand(B-g+5*k-xi**2*(1-r))
            gcd=s.gcd(a,b,extension=ext)
            assert gcd==k
            print(rot,sign,support,gcd)
