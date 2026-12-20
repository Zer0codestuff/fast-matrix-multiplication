"""Exact compatibility on the common sl2 projection for loop-loop antidiagonal P matching."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
w,g,n,m,t=s.symbols('w g n m t');Q=s.QQ.frac_field(g,n,m);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()
def coeff(z,j):
 H=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);L=s.Matrix([1,-w**z]);U=(K.T*H).col_join(L.T*H.T);P=U.inv();q=P[:,0];p=P[:,1];c=j*(w-w*w);cp=-c*w**z;gx=sum(x**3 for x in p)/(3*(p.T*H*p)[0]);gy=sum(x**3 for x in q)/(3*(q.T*H*q)[0]);vx=c*(p[0]+p[1]);vy=cp*(q[0]+(w**(2*z))*q[1]);
 return list(map(res,[(p.T*H*p)[0],(q.T*H*q)[0],gx,gy,vx,vy,c,cp,(p.T*H*q)[0],(K.T*H*L)[0]]))
R0=json.loads(Path('C-FMM-600-repeatP-W4-loop-antidiagonal-rank.json').read_text());O={}
for i,j in product((0,1),repeat=2):
 A,B,u,v,x,y,c,d,h,k=coeff(i,g);aa,bb,uu,vv,xx,yy,cc,dd,hh,kk=coeff(j,1);
 for mode in ('full','single'):
  NN=m if mode=='full' else 0;Binv=s.Matrix([[h,n],[NN,hh]]);B0=Binv.inv().applyfunc(res);C=s.diag(k,kk);D=(C-B0).applyfunc(res);Gc=s.diag(g,1);Gl=s.diag(g*w**i,w**j);E0=(Gc.inv()*D).applyfunc(res);I=s.eye(2);Z=(D.T*E0-Gl).applyfunc(res);F=(E0.T*B0).applyfunc(res); # row p^T B = q^T F
  for k0,l0,N in ((0,1,n),(1,0,NN)):
   if N==0:continue
   a0,b0,gx,gy,x0,y0,e0,f0=(A,bb,u,vv,x,yy,c,dd) if k0==0 else (aa,B,uu,v,xx,y,cc,d)
   left= -F[:,k0]-(y0*I[:,l0]+b0*B0[l0,:].T)/N
   right= x0*E0[k0,:].T+a0*F[:,k0]+N*B0[l0,:].T
   cent= -E0[k0,:].T/e0-gx*F[:,k0]+I[:,l0]/f0+gy*B0[l0,:].T
   Z=Z.col_join(left.T).col_join(right.T).col_join(cent.T)
  if mode=='single':
   Z=Z.col_join((xx*E0[1,:].T+aa*F[:,1]).T).col_join((y*I[:,0]+B*B0[0,:].T).T)
  Z=Z.applyfunc(res);eq=[]
  for ii,jj in combinations(range(Z.rows),2):
   a0=res(Z[[ii,jj],:].det());p0=s.factor(s.fraction(s.cancel(a0))[0]);
   if p0 and p0 not in eq:eq.append(p0)
  sig=f'{i}{j}';D0=res(Binv.det());den=s.fraction(s.cancel(D0))[0];
  eq += [w*w+w+1, 1-t*g*n*den*(m if mode=='full' else 1)]
  if mode=='full' and sig in R0:eq+=[s.sympify(s0) for s0 in R0[sig]['equations']]
  print(sig,mode,'rows',Z.rows,'eqs',len(eq),flush=True)
  G=s.groebner(eq,t,n,m,g,w,domain='QQ',order='grevlex');O[f'{sig}:{mode}']={'equations':list(map(str,eq)),'basis':list(map(str,G))};print(sig,mode,'basis',list(G),flush=True)
  Path('C-FMM-602-repeatP-W4-loop-cross-compat.json').write_text(json.dumps(O,indent=2))
