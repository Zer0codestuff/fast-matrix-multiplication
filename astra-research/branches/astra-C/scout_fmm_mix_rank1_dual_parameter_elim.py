import sympy as S
R=S.Rational
A,Z,e,t=S.symbols('A Z e t')
def build(A,e):
 B=(A-1)/(3*A+1);Ap=(A+1)/(1-3*A)
 a=(A-B)/4;ap=(Ap-A)/4
 y=-(B-e*A)/2
 x=-4*(e*ap-a)-3*y
 c=(2*a+1)*(B+e*A)/2-2*x*a
 return [S.factor(v) for v in (x,y,c)]
x,y,c=build(A,e)
X,Y,C=build(Z,1/e)
den=(3*A-1)*(3*A+1)*(3*Z-1)*(3*Z+1)*e
for j in range(3):
 if j==0: xc,yc=-x,y
 if j==1: xc,yc=x/2-3*y/2,-x/2-y/2
 if j==2: xc,yc=x/2+3*y/2,x/2-y/2
 fs=[S.factor(S.together(f).as_numer_denom()[0]) for f in (xc-e*X,yc-e*Y,-c-e*C)]
 print('phase',j,flush=True)
 if j==0:
  for var,val in ((Z,(1-A)/(3*A+1)),(e,(3*Z+1)/(3*A+1))):
   ff=[S.factor(S.together(f.subs(var,val)).as_numer_denom()[0]) for f in (xc-e*X,yc-e*Y,-c-e*C)]
   print('branch',var,val,ff,flush=True)
 if j==1:
  print('non-opposite', [S.factor(S.together(f.subs(e,(1-9*A*Z-3*A+3*Z)/4)).as_numer_denom()[0]) for f in (xc-e*X,yc-e*Y,-c-e*C)],flush=True)
 gg=S.groebner(fs+[1-t*den],t,e,Z,A)
 gg=[S.factor(v) for v in gg if not v.has(t)]
 print('elim',gg,flush=True)
