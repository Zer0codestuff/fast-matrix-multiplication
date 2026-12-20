"""Exact compatibility on the common sl2 projection for loop-loop antidiagonal P matching."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
w,g,n,m,t=s.symbols('w g n m t');Q=s.QQ.frac_field(g,n,m);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()
def coeff(z,j):
 H=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);L=s.Matrix([1,-w**z]);U=(K.T*H).col_join(L.T*H.T);P=U.inv();q=P[:,0];p=P[:,1];c=j*(w-w*w);cp=-c*w**z;gx=sum(x**3 for x in p)/(3*(p.T*H*p)[0]);gy=sum(x**3 for x in q)/(3*(q.T*H*q)[0]);vx=c*(p[0]+p[1]);vy=cp*(q[0]+(w**(2*z))*q[1]);
 return list(map(res,[(p.T*H*p)[0],(q.T*H*q)[0],gx,gy,vx,vy,c,cp,(p.T*H*q)[0],(K.T*H*L)[0]]))


import sys
R0=json.loads(Path('C-FMM-602-repeatP-W4-loop-cross-compat.json').read_text())
for sig in sys.argv[1:] or ['00','01','11']:
 I,J=map(int,sig);ge=[g,s.S.One];phase=[I,J];E=[coeff(I,g),coeff(J,1)];A,BB,u,v,x,y,c,d,h,k=map(list,zip(*E))
 Binv=s.Matrix([[h[0],n],[m,h[1]]]);B=Binv.inv().applyfunc(res);C=s.diag(*k);G=(C-B).applyfunc(res);Gc=s.diag(g,1);Gl=s.diag(g*w**I,w**J);
 matG=Gc.row_join(G).col_join(G.T.row_join(Gl))
 H=s.zeros(4,4);KC=s.zeros(4,2);LC=s.zeros(4,2);PF=s.zeros(4,2);QF=s.zeros(4,2)
 for a in range(2):
  HH=s.Matrix([[0,w*ge[a]],[w*w*ge[a],0]]);K=s.Matrix([1,-1]);La=s.Matrix([1,-w**phase[a]]);F=(K.T*HH).col_join(La.T*HH.T).inv().applyfunc(res)
  H[2*a:2*a+2,2*a:2*a+2]=HH;KC[2*a:2*a+2,a]=K;LC[2*a:2*a+2,a]=La;PF[2*a:2*a+2,a]=F[:,1];QF[2*a:2*a+2,a]=F[:,0]
 M=(KC-PF*B.T).row_join(LC-QF*B);M=M.applyfunc(res)
 AA=(-M.T*H*QF*s.Matrix([[0,1/m],[1/n,0]])).applyfunc(res)
 BBB=(-PF.T*H*M).applyfunc(res)
 xK=s.diag(*x);yL=s.diag(*y)*s.Matrix([[0,1],[1,0]])
 S_K=matG[:,:2]-M.T*H*KC-AA*xK
 S_L=matG[2:,:]-LC.T*H*M-yL*BBB
 # Null combination between b*(k1),b*(k2), and analog a*(l1),a*(l2).
 V=list(S_K*s.Matrix(c))+list(s.Matrix(d).T*S_L)
 es=[]
 for z in V:
  x0=s.factor(s.fraction(s.cancel(res(z)))[0])
  if x0 and x0 not in es:es.append(x0)
 old=s.groebner(list(map(s.sympify,R0[sig+':full']['basis'])),t,n,m,g,w,order='grevlex',domain='QQ');ned=list(dict.fromkeys(old.reduce(z)[1] for z in es));ned=[z for z in ned if z];print(sig,'star tests',len(es),[str(z) for z in es],'after',len(ned),flush=True)
 gg=s.groebner(list(old)+ned,t,n,m,g,w,order='grevlex',domain='QQ');print(sig,'star result',len(gg),list(gg) if len(gg)<=6 else max(map(lambda x:len(str(x)),gg)),flush=True)
 Path('C-FMM-608-repeatP-W4-loop-star-full-'+sig+'.json').write_text(json.dumps({'new':list(map(str,es)),'basis':list(map(str,gg))},indent=2))
