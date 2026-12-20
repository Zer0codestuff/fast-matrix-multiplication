import sympy as S
R=S.Rational
A,Z,e,t,bq=S.symbols('A Z e t bq')
d=S.sqrt(-3); om=(-1+d)/2; om2=(-1-d)/2
def build(A,e):
 B=(A-1)/(3*A+1);Ap=(A+1)/(1-3*A)
 a=(A-B)/4;ap=(Ap-A)/4
 y=-(B-e*A)/2
 x=-4*(e*ap-a)-3*y
 c=(2*a+1)*(B+e*A)/2-2*x*a
 return [S.factor(v) for v in (x,y,c)]
def pure(A):
 B=(A-1)/(3*A+1)
 u=(A-B+d*(A+B))/4;w=(A-B-d*(A+B))/4
 f=A*(A+2*B-1)/2;g=B*(2*A+B+1)/2
 return (u,w,1,f,g)
def tt(vals,coeff,e):
 u,w,v,f,g=vals
 x,y,c=coeff
 a=x+d*y;b=x-d*y
 up=om2*u+om*b*v/2;wp=om*w+om2*a*v/2
 vp=e*v;gp=f+(c+(1-e)/2)*v
 fp=(gp-a*up-b*wp-c*vp)/e
 return up,wp,vp,fp,gp
def R3(vals):
 u,w,v,f,g=vals
 return S.Matrix([(u+w)/2,(u-w)/(2*d),f])
def dual(vals,j):
 u,w,v,f,g=vals
 return om**(-j)*w,om**j*u,v,g,f
x,y,c=build(A,e)
X,Y,C=build(Z,1/e)
x0=pure(A);xd=tt(x0,(x,y,c),e)
dx=R3(xd)-e*R3(x0)
den=(3*A-1)*(3*A+1)*(3*Z-1)*(3*Z+1)*e
for j in range(3):
 if j==0: xc,yc=-x,y
 if j==1: xc,yc=x/2-3*y/2,-x/2-y/2
 if j==2: xc,yc=x/2+3*y/2,x/2-y/2
 fs=[S.factor(S.together(f).as_numer_denom()[0]) for f in (xc-e*X,yc-e*Y,-c-e*C)]
 print('phase',j,flush=True)
 y0d=pure(Z);ytd=tt(y0d,(X,Y,C),1/e)
 y0=dual(y0d,j);yt=dual(ytd,j)
 dy=R3(yt)-R3(y0)/e
 M=S.Matrix.hstack(dx,dy,R3(y0)-R3(x0)).applyfunc(S.cancel)
 DET=S.factor(S.cancel(M.det()))
 print('det degrees:',S.Poly(S.fraction(DET)[0],A,Z,e).total_degree(),flush=True)
 D,Sden=S.fraction(DET)
 # test saturation by determinant; if any admissible with D≠0, reduce to finite polynomials
 gg=S.groebner(fs+[1-t*den,1-bq*D],t,bq,e,Z,A)
 gg=[S.factor(v) for v in gg if not v.has(t,bq)]
 print('sat det elim',gg,flush=True)
