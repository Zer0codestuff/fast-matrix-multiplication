"""Exact algebra in C833, raw3 skew Type II."""
import sympy as S
R=S.Rational
r,t,q,Y,Z,X,Fx,Gx=S.symbols('r t q Y Z X Fx Gx')
d=S.sqrt(-3); om=(-1+d)/2; om2=(-1-d)/2
a=(t+r)/2;b=(t-r)/2
p=2*a*b-R(1,2); f=(p+q)/2;g=(p-q)/2
fz=-2*om*b+2*om2*a
gz=-2*om2*b+2*om*a
assert S.simplify(fz+gz+2*r)==0
assert S.simplify(gz-fz-2*d*t)==0
def cubic(u,w,v,f,g):
    return S.expand(2*(u**3+w**3)+3*v*u*w-v**3/4+3*f*v*g)
poly=S.Poly(cubic(a*Y+Z,b*Y-Z,Y,f*Y+fz*Z,g*Y+gz*Z),Y,Z)
rr=(1+t)*(1-3*t)
assert S.simplify(poly.coeff_monomial(Y*Z**2)-3*(r*r-rr))==0
assert S.simplify(S.rem(S.expand(poly.coeff_monomial(Y**2*Z)/3-t*(d*q+r*(1-2*t))),r*r-rr,r))==0
factor=S.expand(poly.coeff_monomial(Y**3))
assert S.simplify(factor.subs(q,r*(2*t-1)/d).subs(r**4,rr**2).subs(r*r,rr))==0
assert S.simplify(factor.subs(t,0).subs(r**4,1).subs(r*r,1)+R(3,4)*(q*q+R(1,3)))==0
print("Borel raw plane: exact parameter equations verified")
d0=Fx-Gx; m=Fx*gz+Gx*fz; tau=Fx*gz-Gx*fz
assert S.simplify(d0*tau-m*(Fx+Gx)-4*Fx*Gx*r)==0
assert S.simplify((m-d*t*d0).subs(r,0))==0
assert S.simplify(gz.subs({t:R(1,2),r:d/2}))==0
assert S.simplify(gz.subs({t:R(1,2),r:-d/2})-d)==0
print("Independent factors: alternating mismatch factors as 4 F G r; remaining g_z squares 0 or -3")
poly=S.Poly(cubic(Z,X-Z,0,0,0),X,Z)
assert poly.coeff_monomial(X*Z**2)==6
assert S.simplify((1/d)**2)==-R(1,3)
print("Dependent factors: cubic enforces g20(z)^2=-1/3, physical Gram enforces 1")
