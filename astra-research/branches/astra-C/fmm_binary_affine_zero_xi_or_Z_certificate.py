"""Small exact field check for the affine C809 exceptional cells."""
import sympy as s
I=s.I; ext=I*s.sqrt(3); a=(-3+ext)/6;y=2*a+1
cd=-y;R=s.Rational;r=s.symbols('r')
for rot in (0,1):
    K=R(1,3) if rot==0 else R(-1,3); b=R(3,2)/K
    G=(2*K-1) if rot==0 else -K-1
    for sign in (1,-1):
        p=((2 if rot==0 else -1)+sign)*K-1; q=-2*sign*K
        if p==0:continue
        for sd in (1,-1):
            D=sd*y*R(3,2)
            P=s.expand((9-2*D*r)*(-9-2*sign*D*r)-b*p*(-27-r*r))
            Q=s.expand((G-5*K+9*D*(sign-1)/b-(q+p)*r)*(-27-r*r)-(3*a+1)*(1+r)**3)
            assert s.gcd(P,Q,extension=ext)==1
            print("Z=0",rot,sign,sd,"gcd 1")
K=-R(1,3); b=-R(9,2); G=-R(2,3)
for sign in (1,-1):
    p=(-1+sign)*K-1;q=-2*sign*K
    for sd in (1,-1):
        D=sd*y*R(3,2)
        r=s.simplify((G-5*K+9*D*(sign-1)/b)/(q+p))
        j=s.simplify(2*(r*r+(9-2*D*r)*(-9-2*sign*D*r)/(b*p)))
        W=s.simplify(j+36)
        assert j==-30 and W==6
        N=s.simplify((j+54)/(cd*(3*a+1)*W))
        Z=s.simplify(1+r-(a+1)*N)
        diff=s.expand_complex(s.simplify(N*Z+(3*a+1)*W)).simplify()
        assert diff!=0
        print("xi=0",sign,sd,"defect",diff)
