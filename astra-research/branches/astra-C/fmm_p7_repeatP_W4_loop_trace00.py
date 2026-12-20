"""Exact trace spectral tests of the finite 00/full candidate fibres from C602."""
from pathlib import Path
import sympy as s,json
w=s.exp(2*s.pi*s.I/3).expand(complex=True);Q=s.QQ.algebraic_field(w,s.I)
def c(v):return Q.to_sympy(Q.from_sympy(s.cancel(v)))
def mat(M):return M.applyfunc(c)
O=[]
for g in (s.S.One,w,w*w):
 for sign in (-1,1):
  m=c(g*(-s.Rational(1,6)+sign*s.I/2));n=c(-g/3-m);B=mat(s.Matrix([[2/(3*g),n],[m,s.Rational(2,3)]]).inv());G=mat(s.diag(g,1)-B);
  N=mat(s.diag(g,1).row_join(-G).col_join(G.T.row_join(-s.diag(g,1))));Z=N.nullspace(simplify=c);assert len(Z)==1;P=mat(Z[0]);p,q=P[:2,0],P[2:,0];
  ge=[g,1];A=[c(s.Rational(1,3)/j) for j in ge];Bb=A[:];u=[c(2*(2*w+1)/(9*j**3)/(3*a)) for j,a in zip(ge,A)];v=[-x for x in u];
  H=s.zeros(2,2);l=mat(p.T*B);nn=[n,m];Mhat=[]
  for i,j in enumerate(ge):
   H0=s.Matrix([[0,w*j],[w*w*j,0]]);K=s.Matrix([1,-1]);W=mat((K.T*H0).col_join(K.T*H0.T).inv());qq,pp=W[:,0],W[:,1];F=mat(K*p[i]-pp*l[i]);Mhat.append(F);H[i,i]=c(sum(F[k]*qq[k]*pp[k] for k in range(2)));i0=1-i;
   cf=c(j*(w-w*w));avar=-l[i];bvar=-p[i]+A[i]*l[i];gvar=-p[i]/cf-u[i]*l[i];
   H[i,i0]=c(nn[i]*gvar-u[i]*Bb[i0]*bvar/nn[i]-v[i0]*A[i]*avar)
  X=mat(H*B);tra=c(s.trace(X));quad=c(s.trace(X*X)- (p.T*s.diag(g,1)*p)[0]); out={'g':str(g),'m':str(m),'n':str(n),'trace':str(tra),'square_error':str(quad),'p':[str(x) for x in p],'q':[str(x) for x in q]};O.append(out);print(out,flush=True)
Path('C-FMM-603-repeatP-W4-loop-trace00.json').write_text(json.dumps(O,indent=2))
