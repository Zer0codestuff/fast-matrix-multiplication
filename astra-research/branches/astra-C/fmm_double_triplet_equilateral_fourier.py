"""One-dimensional moment algebra for the final equilateral C735 chart."""
from sympy import *
w=-S.Half+sqrt(-3)/2
A,B,J,U,V,C,D=symbols('A B J U V C D');
def f(z):return factor(expand(z),extension=sqrt(-3))
a=[f(w**i) for i in range(3)];
x=[A+B*z for z in a];y=[A-B*z for z in a]
t=[J+U*z+V/z for z in a];r=[C+D*z for z in a]
F=Matrix([[t[i],1,r[i]] for i in range(3)]);G=Matrix([[t[(i+1)%3],1,r[i]] for i in range(3)]);X,Y,Z=symbols('X Y Z')
h=lambda j,k:f(sum(x[(i+2)%3]*F[i,j]*F[(i+1)%3,k]-y[(i+2)%3]*G[i,j]*G[(i+1)%3,k] for i in range(3)))
d0=f(h(0,1)-h(1,0));S0=f(h(0,1)+h(1,0));Hzz=h(2,2);XZ=f(h(0,2)-h(2,0));K0=f(expand(prod(F*Matrix([X,Y,Z]))-prod(G*Matrix([X,Y,Z]))).coeff(X,1).coeff(Y,1).coeff(Z,1));tau=f(F.det()-G.det());
print('meanX',f(sum(x[(i+1)%3]*x[(i+2)%3]*F[i,0]-y[(i+1)%3]*y[(i+2)%3]*G[i,0] for i in range(3))))
for k in ('d0','S0','Hzz','XZ','K0','tau'):print(k,locals()[k])
print('radical identity',f(d0*tau-K0*S0));print('physical Gram',f(3*K0**2*(prod(x)-prod(y))-d0*d0*Hzz));
