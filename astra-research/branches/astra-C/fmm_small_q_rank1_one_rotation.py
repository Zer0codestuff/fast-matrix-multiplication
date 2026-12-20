import os,itertools,sympy as s
import sys
rot=int(sys.argv[1]) if len(sys.argv)>1 else 0
sgn=int(sys.argv[2]) if len(sys.argv)>2 else 1
case=int(sys.argv[3]) if len(sys.argv)>3 else 0
l,d,p=s.symbols('l d p',nonzero=True)
if len(sys.argv)>4:
 l,d,p=map(s.Rational,sys.argv[4:7])
if case and len(sys.argv)==4:
 assert sgn==-1
 assert len(sys.argv)==4
 l=s.Rational(1,2) if rot==0 else s.Integer(2)
a=1;b=-6*d*d*l/(l+1);m=-1/(2*d*d)
kappa=(1+1/l)/3
prod=((2 if rot==0 else -1)+sgn)*kappa-1
# H21^{-1} = 2*kappa in ordering 0, = -kappa in ordering 1.
# For ordering 1, skew relation reverses sign of kappa=1/(abm), so compensate.
if rot:
 b=-b
 kappa=-kappa
 prod=(-1+sgn)*kappa-1
du=d; dv=sgn*d/b
if case==0: ub=p; vc=prod/p
elif case==1: ub=0;vc=p
elif case==2: ub=p;vc=0
elif case==3: ub=vc=0
assert case==0 or prod==0
def E(i,j):
 M=s.zeros(3);M[i-1,j-1]=1;return M
ru=du*(E(1,1)-E(2,2))+ub*E(1,2)
rv=dv*(E(1,1)-E(2,2))+vc*E(2,1)
h,k,x,y=E(1,3),E(3,1),E(2,3),E(3,2)
P=E(1,1)+E(2,2)
lp=[s.Matrix([[2*a,b]])/3,s.Matrix([[-a,b]])/3,s.Matrix([[-a,-2*b]])/3]
if rot: lp.reverse()
def raw_L(z):
 v=s.Matrix([z[1,2]+s.trace(ru*z),z[2,1]+s.trace(rv*z)])
 return [((f*v)[0]+z[2,2]*0+(z[0,0]+z[1,1])/2) for f in lp]
def raw_P(z,w,t):
 Z,W,T=map(raw_L,(z,w,t))
 return m*(Z[0]*W[1]*T[2]+Z[1]*W[2]*T[0]+Z[2]*W[0]*T[1])
# pairs with known G0 value.
# Formula for symmetric cubic on KA/KB does not depend on rotation once a,b,m fixed
gU=-du+a*0+l*b*kappa**2
gV=-dv-l*a*kappa**2
first=[(x-l*rv,-l*gV),(y+ru,gU),(h,-l*vc)]
second=[(x+rv,gV),(y-l*ru,-l*gU),(k,-l*ub)]
cols=[(P,l),(x,0),(y,0),(h,-l*vc),(k,-l*ub),(E(1,1)-E(2,2),0),(E(1,2),0),(E(2,1),0)]
idx=[(i,j) for i in range(3) for j in range(3)]
def ord_Q(z,w,t):
 (Z,gZ),(W,gW),(T,gT)=z,w,t
 def ab(A,B):return A[2,1]*B[1,2]
 return ab(Z,W)*gT+ab(W,T)*gZ+ab(T,Z)*gW
MM=s.Matrix([[s.factor(s.trace(first[i][0]*second[j][0]*t[0])-raw_P(first[i][0],second[j][0],t[0])-ord_Q(first[i],second[j],t)) for t in cols] for i,j in idx])

if len(sys.argv)>4:
 print((rot,sgn,case,l,d,p,ub,vc),MM.rank(),flush=True)
 Mx=s.Matrix([[s.factor(s.trace(first[i][0]*second[j][0]*t[0])-raw_P(first[i][0],second[j][0],t[0])-ord_Q(first[i],second[j],t)) for t in [(P,l),(x,0),(y,0),(ru,gU),(rv,gV)]] for i,j in idx])

 if rot==1 and l==2 and d==s.Rational(1,2):
  gfree,cx,cy=s.symbols('gfree cx cy')
  MU=MM.copy()
  # Systematically reconstruct g0 R from known evaluations on ru,rv.
  u0,v0=s.symbols('u0 v0');t0=s.Symbol('t0')
  vals=s.solve([du*t0+ub*u0-gU,dv*t0+vc*v0-gV], [t0,u0] if ub else [t0,v0])
  print("G0 R",vals,flush=True)
  gg=[vals.get(v,gfree) for v in [t0,u0,v0]]
  for j,val in enumerate(gg,5):MU[3,j]-=val
  MU[8,3]-=cx;MU[8,4]-=cy
  print("full matrix",MU,flush=True)
  fixed=[]
  for I in itertools.combinations([0,1,2,3,4,7,8],5):
   for J in itertools.combinations(range(MU.cols),5):
    de=s.factor(MU.extract(I,J).det(method="domain-ge"))
    if de and not de.free_symbols:
     fixed.append((I,J,de));break
   if fixed:break
  print("FIXED",fixed,flush=True)
  gy=[]
  for I in itertools.combinations([0,1,2,3,4,7,8],5):
   for J in itertools.combinations(range(MU.cols),5):
    de=s.factor(MU.extract(I,J).det(method="domain-ge"))
    if de:
     gy.append(de)
     G=s.groebner(gy,gfree,cx,cy,domain=s.QQ)
     if list(G)==[1]: break
   if gy and list(G)==[1]:break
  print("grobner with all h/k",list(G),flush=True)
  if list(G)!=[1]:
   sy=list(G)
   for I in itertools.combinations(range(MU.cols),3):
    C,B,A=[s.Matrix(3,3,MU[:,j]) for j in I];Z=s.zeros(3)
    K=A.row_join(B).row_join(Z).col_join((-C).row_join(Z).row_join(B)).col_join(Z.row_join(-C).row_join(-A))
    de=s.factor(K.det(method="domain-ge"))
    if de:
     sy.append(de);G=s.groebner(sy,gfree,cx,cy,domain=s.QQ)
     print("additional",I,de,list(G),flush=True)
     if list(G)==[1]:break
  raise SystemExit
 for I in itertools.combinations(range(Mx.cols),3):
  C,B,A=[s.Matrix(3,3,Mx[:,j]) for j in I];Z=s.zeros(3)
  K=A.row_join(B).row_join(Z).col_join((-C).row_join(Z).row_join(B)).col_join(Z.row_join(-C).row_join(-A))
  print(I,K.rank(),K.det(),flush=True)
 print(Mx,flush=True)
 raise SystemExit
print("variables",rot,sgn,case,flush=True)
for nm,row in zip(idx,MM.tolist()):print(nm,row,flush=True)
# Three block rows plus an exterior row; (1,0) is independent in h/k.

Jrows=[[0,1,4,r] for r in ([2,7] if case==0 else [7] if case==1 else [2])]
Jrows += [list(I) for I in itertools.combinations([0,1,2,4,7,8],5)]
eqs=[]
for I in Jrows:
 for J in itertools.combinations([0,1,2,5,6,7],len(I)):
  det=s.factor(MM.extract(I,J).det(method="domain-ge"))
  num=s.fraction(det)[0]
  if not num:continue
  pp=s.Poly(num,p)
  assert len(pp.terms())==1,(I,J,num)
  pp=s.factor(pp.LC())
  eqs.append(pp)
  print(I,J,det,flush=True)
 zz=s.Symbol('zz')
 sat=d*l*(l+1)
 gs=[d,zz] if case else [d,l,zz]
 G=s.groebner(eqs+[1-zz*sat],*gs,order="grevlex",domain=s.QQ)
 print("SATGROEBNER",I,list(G),flush=True)
 if list(G)==[1]:break
