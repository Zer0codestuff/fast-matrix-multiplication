"""Loop/swapped split W4: mixed external matching and exact common-line constraints."""
from pathlib import Path
from itertools import permutations,product,combinations
import sympy as s,json
w,u,v,l,t=s.symbols('w u v l t');D=s.QQ.frac_field(u,v,l);wp=s.Poly(w*w+w+1,w,domain=D)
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
H=s.Matrix([[0,w,0,0],[w*w,0,0,0],[0,0,0,w],[0,0,w*w,0]]);
K=s.Matrix([[1,0],[0,1],[0,-1],[-1,0]]);CK=K.applyfunc(lambda x:x*x);MX=mat((K.T*H).col_join(CK.T).inv()[:,2:])
W=mat(s.Matrix([[-1,w**(2*i),-w**i] for i in range(3)]));IW=mat(W.inv());By=IW[:2,:].T;Ax=By.copy()
VK=mat((-MX.T*H*K).col_join(s.zeros(1,2)));Bk=mat(W*VK);GK0=cent(W,VK)
BxI=s.Matrix(3,2,s.symbols('b:6'));GxI=s.Matrix(3,2,s.symbols('c:6'));names0=list(BxI)+list(GxI);eq0=[]
for i,j in product(range(2),repeat=2):
 eq0.append((Ax.T*BxI+mat(MX.T*H*MX))[i,j])
 for k in range(2):
  eq0.append(sum(Ax[h,i]*BxI[h,j]*GK0[h,k]+Ax[h,j]*Bk[h,k]*GxI[h,i] for h in range(3))+fermat(K[:,k],MX[:,i],MX[:,j]))
 E,F=s.linear_eq_to_matrix(eq0,names0)
E,F=s.linear_eq_to_matrix(eq0,names0);gSol=mat(E.inv()*F);Bx=s.Matrix(3,2,list(gSol[:6,0]));Gx=s.Matrix(3,2,list(gSol[6:,0]));print('K Bx/Gx',Bx,Gx,flush=True)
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
  coeffs=(u,v,l);B0=mat(s.diag(*coeffs)*By[list(pp),:]);BI=mat(Ax.T*B0+CH);detJ=c(BI.det())
  if not detJ:print(ph,pp,'singular J',flush=True);continue
  # Parameterize the common projection by physical Y-observation y=Vq, with no rational determinant.
  def pc(x):return s.Poly(s.expand(x),w,domain=D).rem(wp).as_expr().expand()
  def PM(X):return X.applyfunc(pc)
  QQ=PM(mat(FY.inv())*BI);PP=PM(mat(Kg.inv())*(C*QQ-GX));XX=PM(mat(FY.T.inv())*(C.T*PP-Lg*QQ))
  ll=PM(s.diag(v*l,u*l,u*v)*Al[list(pp),:]);ay=PM(s.diag(v*l,u*l,u*v)*Ay[list(pp),:]);gy=Gy[list(pp),:];gl=Gl[list(pp),:]
  Z=PM((BI.T*XX-GX.T*PP).col_join(-u*v*l*Ax*XX-ll*QQ+ay).col_join(Bk*PP-Bx*XX+B0).col_join(GK0*PP-Gx*XX-gl*QQ+gy))
  print(ph,pp,'lines built',flush=True)
  news=[]
  for i,j in combinations(range(Z.rows),2):
   m0=s.factor(pc(Z[[i,j],:].det()))
   if m0 and m0 not in news:news.append(m0)
  den=s.fraction(s.cancel(detJ))[0];base=s.groebner(news+[w*w+w+1,1-t*u*v*l*den],t,u,v,l,w,domain='QQ',order='grevlex')
  print(ph,pp,len(news),len(base),list(base) if len(base)<=8 else 'big',flush=True)
  O[f'{ph}:{pp}']={'equations':list(map(str,news)),'basis':list(map(str,base))};Path('C-FMM-621-repeatP-W4-both-swapped-observation.json').write_text(json.dumps(O,indent=2))
