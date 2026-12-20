"""Exact one-variable reduction in C855 (two equal mixed ratios, real)."""
import sympy as S
R=S.Rational
A=S.symbols('A')
B=(A-1)/(3*A+1)
Ap=(A+1)/(1-3*A)
a=(A-B)/4; ap=(Ap-A)/4
for sign in [1,-1]:
    e=sign*(A+1)*(3*A-1)/((A-1)*(3*A+1))
    assert S.factor(a*(2*a+1)-e**2*ap*(2*ap+1))==0
    y=-S.sqrt(3)/2*(B-e*A)
    x=-4*(e*ap-a)-S.sqrt(3)*y
    c= -(2*a+1)*B/2-e*(2*a+1)*A/2-2*x*a
    mu=(y-S.sqrt(3)*x)/4
    residual=S.factor((2*a+1)*A/2+c+(1-e)/2-mu*S.sqrt(3)*A+e*(2*ap+1)*A/2)
    truth=(-3*(A+1)*(A*A+1)*(3*A*A+1) if sign==1 else 3*(A+1)*(3*A*A-1)*(3*A*A+1))/(2*(A-1)*(3*A+1)**2)
    assert S.factor(residual-truth)==0
    print("e branch",sign,"residual",residual)
    if sign==-1:
        assert all(S.simplify(e.subs(A,rr))==1 for rr in (1/S.sqrt(3),-1/S.sqrt(3)))
e=S.symbols('e',nonzero=True)
y=S.sqrt(3)/2
x=-4*(e*R(1,4)-R(1,4))-S.sqrt(3)*y
c=(e-1)/2
theta=S.simplify(c+x/2)
assert theta==-R(3,4)
print("sole exceptional pair gives theta",theta,"and Gram rank 1")
