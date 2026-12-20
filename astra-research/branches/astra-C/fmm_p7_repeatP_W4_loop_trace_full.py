"""Exact compatibility on the common sl2 projection for loop-loop antidiagonal P matching."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
w,g,n,m,t=s.symbols('w g n m t');Q=s.QQ.frac_field(g,n,m);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()
def coeff(z,j):
 H=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);L=s.Matrix([1,-w**z]);U=(K.T*H).col_join(L.T*H.T);P=U.inv();q=P[:,0];p=P[:,1];c=j*(w-w*w);cp=-c*w**z;gx=sum(x**3 for x in p)/(3*(p.T*H*p)[0]);gy=sum(x**3 for x in q)/(3*(q.T*H*q)[0]);vx=c*(p[0]+p[1]);vy=cp*(q[0]+(w**(2*z))*q[1]);
 return list(map(res,[(p.T*H*p)[0],(q.T*H*q)[0],gx,gy,vx,vy,c,cp,(p.T*H*q)[0],(K.T*H*L)[0]]))

import sys,time
R0=json.loads(Path('C-FMM-602-repeatP-W4-loop-cross-compat.json').read_text());O={}
for sig in sys.argv[1:] or ['00','01','10','11']:
 i,j=map(int,sig);ge=[g,s.S.One];phase=[i,j];E=[coeff(i,g),coeff(j,1)];A,BB,u,v,x,y,c,d,h,k=map(list,zip(*E))
 Binv=s.Matrix([[h[0],n],[m,h[1]]]);B=Binv.inv().applyfunc(res);C=s.diag(*k);G=(C-B).applyfunc(res);Gc=s.diag(g,1);Gl=s.diag(g*w**i,w**j);P=(Gc.inv()*G).applyfunc(res);L=(P.T*B).applyfunc(res);Z=(G.T*P-Gl).applyfunc(res);I=s.eye(2);W={};rows=[]
 for a in range(2):
  b=1-a;N=(n,m)[a];H=s.Matrix([[0,w*ge[a]],[w*w*ge[a],0]]);K=s.Matrix([1,-1]);La=s.Matrix([1,-w**phase[a]]);F=(K.T*H).col_join(La.T*H.T).inv().applyfunc(res);pF=F[:,1];qF=F[:,0];
  KF=(K*P[a,:]-pF*L[:,a].T).applyfunc(res)
  W[a,a]=((s.Matrix([pF[k]*qF[k] for k in range(2)]).T)*KF).applyfunc(res)
  are=-L[:,a].T;bre=x[a]*P[a,:]+A[a]*L[:,a].T;gre=-P[a,:]/c[a]-u[a]*L[:,a].T
  W[a,b]=(N*gre-u[a]*BB[b]*bre/N-v[b]*A[a]*are).applyfunc(res)
  rows.extend([are-(y[b]*I[b,:]+BB[b]*B[b,:])/N,bre+N*B[b,:],gre+I[b,:]/d[b]+v[b]*B[b,:]])
 Z=Z.col_join(s.Matrix.vstack(*rows)).applyfunc(res)
 T=sum((W[a,b]*B[b,a] for a,b in product(range(2),repeat=2)),s.zeros(1,2)).applyfunc(res)
 new=[s.factor(s.fraction(s.cancel(res(row[0]*T[1]-row[1]*T[0])))[0]) for row in (Z[k,:] for k in range(Z.rows))]
 new=list(dict.fromkeys(z for z in new if z));D=R0[sig+':full'];es=list(map(s.sympify,D['equations']));old=s.groebner(list(map(s.sympify,D['basis'])),t,n,m,g,w,order='grevlex',domain='QQ');new2=[old.reduce(z)[1] for z in new];new2=list(dict.fromkeys(z for z in new2 if z));print(sig,'trace min',len(new),len(new2),'lens',list(map(lambda x:len(str(x)),new2)),flush=True)
 gg=s.groebner(list(old)+new2,t,n,m,g,w,order='grevlex',domain='QQ');print(sig,'trace result',len(gg),list(gg) if len(gg)<=6 else max(map(lambda x:len(str(x)),gg)),flush=True)
 O[sig]={'trace_numerators':[str(s.factor(s.fraction(s.cancel(e))[0])) for e in T],'new':[str(x) for x in new],'basis':[str(x) for x in gg]};Path('C-FMM-605-repeatP-W4-loop-trace-full-'+sig+'.json').write_text(json.dumps(O[sig],indent=2))
