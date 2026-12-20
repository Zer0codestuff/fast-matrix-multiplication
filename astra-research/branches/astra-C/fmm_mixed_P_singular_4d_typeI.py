"""Exact scalar reductions for C829; use SymPy over Q(sqrt(-3))."""
import sympy as S
R=S.Rational
t=S.symbols('t')
a=-3+14*t*t-27*t**4
b=8*(3*t*t-1)**3-(1-3*t)**3*(1-t)**2*(1+t)
assert S.gcd(a,b)==1
assert S.expand(S.rem(b,a,t)-16*t*(t-1)**2)==0
print("visible v!=0, gcd:", S.gcd(a,b))
u=S.symbols('u', nonzero=True)
d=S.sqrt(-3)
w=3/u
v,Z,s,p=S.symbols('v Z s p')
repl={u**3:-3*d,u**(-3):1/(-3*d)}
def red(x):
    return S.simplify(S.expand(x).subs(repl))
for q, want in [(2,-R(4,27)),(-6,0)]:
    beta=-q/(2*d*u)
    poly=S.Poly(S.expand(2*((u*Z)**3+(w*Z+beta*v)**3)+3*v*(u*Z)*(w*Z+beta*v)-v**3/4-3*v*(q*Z+s)**2/4),Z,v,s)
    assert red(poly.coeff_monomial(Z**3))==0
    assert red(poly.coeff_monomial(Z**2*v))==0
    ell=red((6*w*beta**2+3*u*beta)/(R(3,2)*q))
    residual=red(2*beta**3-R(1,4)-3*ell**2/4)
    assert residual==want
    print("visible v=0, q =",q,"L=",ell,"residual=",residual)
b=-d
k=S.symbols('k')
G=S.Matrix([[-6,-b,0],[-b,R(1,2),R(1,2)],[0,R(1,2),k]])
assert S.simplify(G.det())==R(3,2)
f=S.Matrix([-3,0,R(1,2)])
g=S.Matrix([3,0,R(1,2)])
vrow=S.Matrix([0,1,0])
A=S.Matrix.hstack(f,vrow,g).det()
assert A==-3 and A*A != -2*G.det()
print("Gram determinant", G.det(), "raw alternant square", A*A, "physical", -2*G.det())
