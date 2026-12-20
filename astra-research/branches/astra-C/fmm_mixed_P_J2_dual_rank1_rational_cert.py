"""Exact saturated elimination for C857. All arithmetic after the Fourier coordinate conversion is rational."""
import sympy as S
R=S.Rational
A,Z,e,t,bq=S.symbols('A Z e t bq')
delta=S.sqrt(-3); om=(-1+delta)/2
def data(A,e):
 B=(A-1)/(3*A+1);Ap=(A+1)/(1-3*A)
 a=(A-B)/4;ap=(Ap-A)/4
 y=-(B-e*A)/2
 x=-4*(e*ap-a)-3*y
 c=(2*a+1)*(B+e*A)/2-2*x*a
 return [S.factor(v) for v in (x,y,c)]
def pure(A):
 B=(A-1)/(3*A+1)
 u=(A-B+delta*(A+B))/4;w=(A-B-delta*(A+B))/4
 f=A*(A+2*B-1)/2;g=B*(2*A+B+1)/2
 return (u,w,1,f,g)
def tt(vals,coeff,e):
 u,w,v,f,g=vals
 x,y,c=coeff
 a=x+delta*y;b=x-delta*y
 up=om**2*u+om*b*v/2;wp=om*w+om**2*a*v/2
 vp=e*v;gp=f+(c+(1-e)/2)*v
 fp=(gp-a*up-b*wp-c*vp)/e
 return up,wp,vp,fp,gp
def R3(vals):
 u,w,v,f,g=vals
 return S.Matrix([(u+w)/2,(u-w)/(2*delta),f])
def dual(vals,j):
 u,w,v,f,g=vals
 return om**(-j)*w,om**j*u,v,g,f
x,y,c=data(A,e)
X,Y,C=data(Z,1/e)
x0=pure(A);xd=tt(x0,(x,y,c),e)
dx=R3(xd)-e*R3(x0)
den=(3*A-1)*(3*A+1)*(3*Z-1)*(3*Z+1)*e
for j in range(3):
 if j==0: xc,yc=-x,y
 if j==1: xc,yc=x/2-3*y/2,-x/2-y/2
 if j==2: xc,yc=x/2+3*y/2,x/2-y/2
 fs=[S.factor(S.together(f).as_numer_denom()[0]) for f in (xc-e*X,yc-e*Y,-c-e*C)]
 y0d=pure(Z);ytd=tt(y0d,(X,Y,C),1/e)
 y0=dual(y0d,j);yt=dual(ytd,j)
 dy=R3(yt)-R3(y0)/e
 M=S.Matrix.hstack(dx,dy,R3(y0)-R3(x0)).applyfunc(S.cancel)
 DET=S.factor(S.cancel(M.det()))
 N,dd=S.fraction(DET)
 # Our variable choices have reduced all equations to QQ.
 N=S.Poly(N,A,Z,e,domain=S.QQ).as_expr()
 gg=S.groebner(fs+[1-t*den,1-bq*N],t,bq,e,Z,A,domain=S.QQ)
 if j in (0,2):
    goals=[3*A*A-1,e-3*A+2,A+Z]
 else:
    goals=[(9*A*A-5)*(3*A*A-3*A-2)*(3*A*A+3*A-2),
           81*A**5-81*A**4-207*A**3+189*A**2+90*A+16*e-64,
           27*A**5-69*A**3+26*A+4*Z]
 assert all(gg.reduce(p)[1]==0 for p in goals)
 print('phase',j,': all saturated polynomial membership checks pass')
p=(-81*A**5+81*A**4+207*A**3-189*A**2-90*A+64)/16
assert S.rem(p,9*A*A-5,A)==-1
assert S.rem(p,3*A*A-3*A-2,A)==R(5,2)-R(3,2)*A
assert S.rem(p,3*A*A+3*A-2,A)==1-R(3,2)*A
gamma=(3*A*A+1)/(4*(3*A+1))
assert S.rem(S.together(gamma-(3*A-1)/6).as_numer_denom()[0],9*A*A-5,A)==0
print('all finite branches violate rational e or rational gamma')
