"""Necessary rank-three test on the star + Q dyads for full off-diagonal loop matching."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
w,g,n,m,t=s.symbols('w g n m t');Q=s.QQ.frac_field(g,n,m);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()

def coeff(z,j):
 H=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);L=s.Matrix([1,-w**z]);U=(K.T*H).col_join(L.T*H.T);P=U.inv();q=P[:,0];p=P[:,1];
 return list(map(res,[(p.T*H*p)[0],(q.T*H*q)[0],sum(x**3 for x in p),sum(x**3 for x in q),sum(x*x*y for x,y in zip(p,q)),sum(x*y*y for x,y in zip(p,q)),(p.T*H*q)[0],(q.T*H*p)[0]]))
out={}
for i,j in product((0,1),repeat=2):
 A,B,C,D,E,F,h,k=coeff(i,g);a,b,c,d,e,f,hh,kk=coeff(j,1);u=C/(3*A);v=D/(3*B);x=c/(3*a);y=d/(3*b);M1=res(A*b/n);M2=res(a*B/m);
 C1=res(u*(n+M1)-A*y);D1=res(y*(n+M1)-b*u);C2=res(x*(m+M2)-a*v);D2=res(v*(m+M2)-B*x);
 W=s.Matrix([[-F*C1/E,D2],[D1,-f*C2/e],[k*C1/E-M1,kk*C2/e-M2],[n-h*C1/E,m-hh*C2/e]])
 es=[]
 for U in combinations(range(4),2):
  d0=res(W[list(U),:].det());v0=s.factor(s.fraction(s.cancel(d0))[0]);
  if v0 not in es and v0:es.append(v0)
 print(i,j,'equations',len(es),[str(x) for x in es[:3]],flush=True)
 G=s.groebner([*es,w*w+w+1,1-t*g*n*m],t,n,m,g,w,domain='QQ',order='grevlex');out[f'{i}{j}']={'equations':list(map(str,es)),'groebner':list(map(str,G))};print(i,j,'basis',list(G),flush=True)
 Path('C-FMM-600-repeatP-W4-loop-antidiagonal-rank.json').write_text(json.dumps(out,indent=2))
