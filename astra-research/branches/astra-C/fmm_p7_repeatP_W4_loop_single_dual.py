"""Common Gram chart for one offdiagonal 00, dual comparison in an abstract oriented sl2."""
import sympy as s,json
from pathlib import Path
from itertools import combinations
n,w,L=s.symbols('n w L');D=s.QQ.frac_field(n,w);D0=s.QQ.frac_field(n)
pl=s.Poly(L**2+s.Rational(3,8),L,domain=D);pw=s.Poly(w*w+w+1,w,domain=D0)
def cw(x):
 a,b=s.fraction(s.cancel(x));return (s.Poly(a,w,domain=D0)*s.Poly(b,w,domain=D0).invert(pw)).rem(pw).as_expr().expand()
def c(x):
 a,b=s.fraction(s.cancel(x));b1=s.Poly(b,L,domain=D).rem(pl)
 r=sum(cw(t)*L**k[0] for k,t in b1.terms());ir=s.Poly(r,L,domain=D).invert(pl)
 a1=(s.Poly(a,L,domain=D)*ir).rem(pl)
 return sum(cw(t)*L**k[0] for k,t in a1.terms()).expand()
def mat(x):return x.applyfunc(c)
def f(x):return s.factor(s.fraction(s.cancel(c(x)))[0])
def E(k):
 return s.eye(7)[:,k]
O={}
for eps in (1,):
 g=1/(9*n*n);l=L
 GK=s.diag(g,1);GR=s.diag(g,1,-2*g);G=s.Matrix([[-g/2,9*g*n/4],[0,-s.S.Half]])
 P=GK.inv()*G;RR=P.col_join(s.Matrix([[l,3*n*l/2]]));assert mat(RR.T*GR*RR-GK)==s.zeros(2,2)
 BI=s.Matrix([[2/(3*g),n],[0,s.Rational(2,3)]]);B=BI.inv()
 H=s.zeros(4,4);KC=s.zeros(4,2);PF=s.zeros(4,2);QF=s.zeros(4,2)
 for j,ga in enumerate((g,1)):
  HH=s.Matrix([[0,w*ga],[w*w*ga,0]]);K=s.Matrix([1,-1]);F=mat((K.T*HH).col_join(K.T*HH.T).inv())
  H[2*j:2*j+2,2*j:2*j+2]=HH;KC[2*j:2*j+2,j]=K;PF[2*j:2*j+2,j]=F[:,1];QF[2*j:2*j+2,j]=F[:,0]
 M1=mat(KC-PF*B.T);M2=mat(KC-QF*B);M=mat(M1.row_join((M2[:,0]-M1*P[:,0])/l).row_join(PF).row_join(QF));assert mat(M[:,:3]*RR-M2)==s.zeros(4,2)
 beta=s.zeros(7,7);beta[:3,:3]=GR;beta[3:5,5:7]=BI;S=mat(beta-M.T*H*M)
 assert mat(S[3:5,5:7]-s.Matrix([[0,n],[0,0]]))==s.zeros(2,2)
 Ka=mat(s.eye(3)[:,:2].col_join(B.T).col_join(s.zeros(2,2)));La=mat(RR.col_join(s.zeros(2,2)).col_join(B))
 assert mat(M*Ka-KC)==s.zeros(4,2) and mat(M*La-KC)==s.zeros(4,2)
 Zd=mat(s.Matrix([g*RR.row_join(s.eye(3)[:,i]).det() for i in range(3)]+[0]*4))
 Acan=mat((M.T*KC.applyfunc(lambda x:x*x)).row_join(-g*E(2)))
 Bcan=mat((M.T*KC.applyfunc(lambda x:x*x)).row_join(Zd))
 def transform(t):
  return s.Matrix([[-1,0,0],[0,1,0],[-1,t*t,-t]]).inv()
 t=-g
 A=mat(Acan*transform(t));V=list(range(5));W=[0,1,2,5,6]
 # A basis as above is required only on V; this solve recovers true B on all D.
 ii=(2,3,4);BD=mat((A[list(ii),:].inv()*S[list(ii),:]).T)
 assert mat(A[V,:]*BD.T-S[V,:])==s.zeros(5,7)
 assert mat(BD.T*La)==s.zeros(3,2)
 BT=mat(Bcan*transform(t))
 eq=[]
 for a,b in enumerate((1,2,0)):
  AA=BD[W,a];BB=BT[W,b]
  assert any(AA) and any(BB)
  eq += [f(AA[i]*BB[j]-AA[j]*BB[i]) for i,j in combinations(range(5),2)]
 fs=list(dict.fromkeys(x for x in eq if x));t0=s.symbols('s');gg=s.groebner(fs+[1-t0*n,w*w+w+1,L**2+s.Rational(3,8)],t0,n,L,w,domain='QQ',order='grevlex')
 print(eps,'nonzero',len(fs),'basis',list(gg),flush=True)
 O[str(eps)]={'basis':[str(x) for x in gg],'minors':list(map(str,fs))}
 Path('C-FMM-610-repeatP-W4-loop-single-dual.json').write_text(json.dumps(O,indent=2))
