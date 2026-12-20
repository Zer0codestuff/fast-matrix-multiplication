"""Exact compatibility on the common sl2 projection for loop-loop antidiagonal P matching."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
w,g,n,m,t=s.symbols('w g n m t');Q=s.QQ.frac_field(g,n,m,t);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()
def coeff(z,j):
 H=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);L=s.Matrix([1,-w**z]);U=(K.T*H).col_join(L.T*H.T);P=U.inv();q=P[:,0];p=P[:,1];c=j*(w-w*w);cp=-c*w**z;gx=sum(x**3 for x in p)/(3*(p.T*H*p)[0]);gy=sum(x**3 for x in q)/(3*(q.T*H*q)[0]);vx=c*(p[0]+p[1]);vy=cp*(q[0]+(w**(2*z))*q[1]);
 return list(map(res,[(p.T*H*p)[0],(q.T*H*q)[0],gx,gy,vx,vy,c,cp,(p.T*H*q)[0],(K.T*H*L)[0]]))


from itertools import product
ge=[g,s.S.One];phase=[1,1];E=[coeff(1,g),coeff(1,1)];A,BB,u,v,x,y,c,d,h,k=map(list,zip(*E))
O={}
for sign in (-1,1):
 n0=res(sign*w*w/(3*g*g));m0=res(sign*g*w*w/3)
 print("sign",sign,flush=True)
 Binv=s.Matrix([[h[0],n0],[m0,h[1]]]);B=Binv.inv().applyfunc(res);C=s.diag(*k);G=(C-B).applyfunc(res);Gc=s.diag(g,1);Gl=s.diag(g*w,w);P=(Gc.inv()*G).applyfunc(res);L=(P.T*B).applyfunc(res);Z=(G.T*P-Gl).applyfunc(res)
 rows=[]
 for a in range(2):
  b=1-a;N=(n0,m0)[a];I=s.eye(2);are=-L[:,a].T;bre=x[a]*P[a,:]+A[a]*L[:,a].T;gre=-P[a,:]/c[a]-u[a]*L[:,a].T
  rows.extend([are-(y[b]*I[b,:]+BB[b]*B[b,:])/N,bre+N*B[b,:],gre+I[b,:]/d[b]+v[b]*B[b,:]])
 ZA=Z.col_join(s.Matrix.vstack(*rows)).applyfunc(res)
 print('first row:',ZA[0,:],flush=True)
 q=ZA[0,:].T
 q=s.Matrix((-q[1]/q[0],1)).applyfunc(res);p0=(P*q).applyfunc(res);lp=(L.T*q).applyfunc(res);W=s.zeros(2,2)
 for a in range(2):
  b=1-a;N=(n0,m0)[a];H=s.Matrix([[0,w*ge[a]],[w*w*ge[a],0]]);K=s.Matrix([1,-1]);La=s.Matrix([1,-w**phase[a]]);F=(K.T*H).col_join(La.T*H.T).inv().applyfunc(res);pF=F[:,1];qF=F[:,0];
  KF=(K*p0[a]-pF*lp[a]).applyfunc(res)
  W[a,a]=res(sum(pF[k]*qF[k]*KF[k] for k in range(2)))
  are=-lp[a];bre=x[a]*p0[a]+A[a]*lp[a];gre=-p0[a]/c[a]-u[a]*lp[a]
  W[a,b]=res(N*gre-u[a]*BB[b]*bre/N-v[b]*A[a]*are)
 T=(W*B).applyfunc(res);E2=s.factor(res(s.trace(T*T)-(p0.T*Gc*p0)[0]));print('q,p',q,p0,'trace',res(s.trace(T)),'square',E2,flush=True)
 R0=json.loads(Path('C-FMM-609-repeatP-W4-loop-trace-star-11.json').read_text());es=[]
 for h0 in R0['basis']:
  q0=res(s.sympify(h0).subs({n:n0,m:m0}));q0=s.factor(s.fraction(s.cancel(q0))[0]);q0 and es.append(q0)
 ez=s.factor(s.fraction(s.cancel(E2))[0]);nz=s.factor(s.fraction(s.cancel(ZA[0,0]))[0]);print('equations',es,'extra',ez,'nonzero assumed',nz,flush=True)
 hh=s.symbols('hh')
 O[str(sign)]={'row_pivot':str(nz),'quadratic_error':str(E2),'equations':list(map(str,es)),'charts':{}}
 for name,els in [('pivot-zero',[nz]),('pivot-nonzero',[1-hh*nz,ez])]:
  J=s.groebner(es+els+[w*w+w+1],hh,t,g,w,order='grevlex',domain='QQ');print(name,list(J),flush=True);O[str(sign)]['charts'][name]=list(map(str,J))
 G=s.groebner([g**6+g**3+1,w*w+w+1],g,w,domain='QQ'); O[str(sign)]['small_square_numerator']=str(G.reduce(ez)[1]); print('small numerator',O[str(sign)]['small_square_numerator'],flush=True)
Path('C-FMM-611-repeatP-W4-loop-square11.json').write_text(json.dumps(O,indent=2))
