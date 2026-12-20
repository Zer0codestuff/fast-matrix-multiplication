"""Loop/swapped split W4: mixed external matching and exact common-line constraints."""
from pathlib import Path
from itertools import permutations,product,combinations
import sympy as s,json
w,u,v,t=s.symbols('w u v t');D=s.QQ.frac_field(u,v);wp=s.Poly(w*w+w+1,w,domain=D)
def c(x):
 a,b=s.fraction(s.cancel(x));return (s.Poly(a,w,domain=D)*s.Poly(b,w,domain=D).invert(wp)).rem(wp).as_expr().expand()
def mat(x):return x.applyfunc(c)
def fermat(x,y,z):return c(sum(x[i]*y[i]*z[i] for i in range(4)))
def cent(W,V):
 B=mat(W*V);G=s.zeros(3,2)
 for i in range(3):
  G[i,0]=c(-W[i,0]/B[i,0]) if B[i,0]!=0 else c(-W[i,2]/B[i,1])
  G[i,1]=c(-W[i,1]/B[i,1]) if B[i,1]!=0 else c(W[i,2]/B[i,0])
 return G
H=s.Matrix([[0,w,0,0],[w*w,0,0,0],[0,0,0,w],[0,0,w*w,0]]);K=s.Matrix([[1,0],[-1,0],[0,1],[0,-1]]);
CK=K.applyfunc(lambda x:x*x);MX=mat((K.T*H).col_join(CK.T).inv()[:,2:]);WK=s.Matrix([[-1,0,0],[0,1,0],[-1,1,1]]);
Ax=s.Matrix([[1,0],[0,1],[0,0]]);Gx=s.zeros(3,2)
Aw=mat(MX.T*H*MX);assert Aw[0,1]==Aw[1,0]==0
for j in range(2):Gx[j,j]=c(fermat(MX[:,j],MX[:,j],MX[:,j])/(3*Aw[j,j]))
GK0=cent(WK,mat(s.diag(1,1,0)*(-MX.T*H*K).col_join(s.zeros(1,2))))
W=mat(s.Matrix([[-1,w**(2*i),-w**i] for i in range(3)]));IW=mat(W.inv());By=IW[:2,:].T
O={}
for ph in range(3):
 L=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));CL=L.applyfunc(lambda x:x*x);det=c((H.T*K).row_join(H*L).det())
 if det==0:print('phase',ph,'singular covariance',flush=True);continue
 MY=mat((L.T*H.T).col_join(CL.T).inv()[:,2:])
 VL=mat((-MY.T*H.T*L).col_join(s.zeros(1,2)));Al=mat(W*VL);Gl=cent(W,VL)
 AyI=s.Matrix(3,2,s.symbols('a:6'));GyI=s.Matrix(3,2,s.symbols('g:6'));names=list(AyI)+list(GyI);eq=[]
 for i,j in product(range(2),repeat=2):
  eq.append((AyI.T*By+mat(MY.T*H*MY))[i,j])
  for k in range(2):
   eq.append(sum(Al[h,k]*By[h,i]*GyI[h,j]+AyI[h,i]*By[h,j]*Gl[h,k] for h in range(3))+fermat(L[:,k],MY[:,i],MY[:,j]))
 E,F=s.linear_eq_to_matrix(eq,names);gSol=mat(E.inv()*F);Ay=s.Matrix(3,2,list(gSol[:6,0]));Gy=s.Matrix(3,2,list(gSol[6:,0]));print('phase',ph,'Ay/Gy',Ay,Gy,flush=True)
 Kg=mat(K.T*H*K);Lg=mat(L.T*H*L);C=mat(K.T*H*L);GX=mat(K.T*H*MY);FY=mat(MX.T*H*L);CH=mat(MX.T*H*MY)
 for pp in permutations(range(3)):
  coeffs=(u,v,1);B0=mat(s.diag(*coeffs)*By[list(pp),:]);BI=mat(B0[:2,:]+CH);detJ=c(BI.det())
  if not detJ:print(ph,pp,'singular J',flush=True);continue
  # Iterate after clearing the known nonzero denominators rather than canonicalizing rational entries.
  def pc(x):return s.Poly(s.expand(x),w,domain=D).rem(wp).as_expr().expand()
  def PM(X):return X.applyfunc(pc)
  Jad=PM(BI.adjugate());Un=PM(Jad.T*GX.T);Vn=PM(Jad*FY);Gn=PM(detJ*C-GX*Jad*FY);Pn=PM(Kg.inv()*Gn)
  ll=PM(s.diag(v,u,u*v)*Al[list(pp),:]);ay=PM(s.diag(v,u,u*v)*Ay[list(pp),:]);gy=Gy[list(pp),:];gl=Gl[list(pp),:]
  Z=PM((Gn.T*Pn-detJ**2*Lg).col_join(-u*v*Ax*Un*Pn-ll*detJ**2+ay*Vn*detJ).col_join((GK0*Pn*detJ-Gx*Un*Pn-gl*detJ**2+gy*Vn*detJ)[:2,:]))
  print(ph,pp,'lines built',flush=True)
  news=[]
  for i,j in combinations(range(Z.rows),2):
   m0=s.factor(pc(Z[[i,j],:].det()))
   if m0 and m0 not in news:news.append(m0)
  den=s.fraction(s.cancel(detJ))[0];base=s.groebner(news+[w*w+w+1,1-t*u*v*den],t,u,v,w,domain='QQ',order='grevlex')
  print(ph,pp,len(news),len(base),list(base) if len(base)<=8 else 'big',flush=True)
  O[f'{ph}:{pp}']={'equations':list(map(str,news)),'basis':list(map(str,base))};Path('C-FMM-619-repeatP-W4-mixed-cross.json').write_text(json.dumps(O,indent=2))
