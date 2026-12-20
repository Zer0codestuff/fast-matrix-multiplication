import sympy as S
R=S.Rational
A,e=S.symbols('A e',real=True); d=S.sqrt(-3); om=(-1+d)/2; om2=(-1-d)/2; root=S.sqrt(3)
def data(A,e):
 B=(A-1)/(3*A+1);Ap=(A+1)/(1-3*A)
 z=(A-B)/4;zp=(Ap-A)/4
 y=-(B-e*A)/2
 x=-4*(e*zp-z)-3*y
 c=(2*z+1)*(B+e*A)/2-2*x*z
 return [S.factor(v) for v in (x,y,c)]
def pure(A):
 B=(A-1)/(3*A+1); z=(A-B)/4
 h=root*(A+B)/4
 f=root*A*h-(2*z+1)*A/2
 g=root*B*h+(2*z+1)*B/2
 return S.Matrix([z+S.I*h,z-S.I*h,1,f,g]).applyfunc(S.factor)
x,y,c=data(A,e)
lam=x+d*y;b=x-d*y
H=S.Matrix([[0,2*om,0,0],[2*om2,0,0,0],[lam,b,c+R(1,2),e],[0,0,1,0]])
T=H.inv()*H.T
x0=pure(A)[:4,0]
y0d=pure(-A)
y0=S.Matrix([om2*y0d[1],om*y0d[0],y0d[2],y0d[4]])
M=S.Matrix.hstack(x0,T*x0,y0,T.inv()*y0).applyfunc(S.cancel)
print('U membership Y', S.factor(S.cancel(lam*y0[0]+b*y0[1]+c*y0[2]+e*y0[3]-y0d[3])))
print('det', S.factor(S.cancel(M.det())))
