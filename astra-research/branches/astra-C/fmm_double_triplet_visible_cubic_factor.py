"""Symbolic visible-point cubic coefficient test for C725 continuation."""
from sympy import symbols, expand, factor, Poly, cancel, discriminant
lam,t,M,X,Y,s=symbols('l t M X Y s');mu=1
A=1-t**2;B=lam**2-t**2;L=(1+lam)/2;D=1-lam**2
m=M+Y;x=X+Y;y=Y
Q=A*x*x-B*y*y+(x+lam*y)*s
F=D*m**3-3*m*Q+2*A*x**3-2*B*y**3+3*(1+t)*x*x*s-3*(-lam+t)*y*y*s+3/(1-t)*x*s**2+3*lam/(-lam-t)*y*s**2+s**3/((1-t)*A)-lam**2*s**3/((-lam-t)*B)
F=Poly(expand(F),Y);print('nonzero degree in Y',F.degree());print('Y² coefficient',factor(F.nth(2)))
beta=D*M-A*X-L*s
H=F.nth(1);Q1=factor(H-3/D*beta**2)
print('Q1=',Q1)
print('discQ1=',factor(discriminant(Q1,s)))
F0=F.nth(0);Z=factor(F0.subs(M,(A*X+L*s)/D))
Z1=factor(F0.diff(M).subs(M,(A*X+L*s)/D));print('first jet=',Z1)
E=Poly(Z1,X,s);H=Poly(Q1,X,s);D2=[(2,0),(1,1),(0,2)]
for i,j in [(0,1),(0,2),(1,2)]:
 print('cross',i,j,factor(E.coeff_monomial(D2[i])*H.coeff_monomial(D2[j])-E.coeff_monomial(D2[j])*H.coeff_monomial(D2[i])))
print('Q1 t=0:',factor(Q1.subs(t,0)))
print('jet 0 at Q1 t=0:',factor(Z.subs(t,0).subs(s,-2*lam*X/(lam+1))))
print('F0 t=0 beta plane:',factor(Z.subs(t,0)))
print('first derivative along s at t=0 double line:',factor(Z.diff(s).subs(t,0).subs(s,-2*lam*X/(lam+1))))
