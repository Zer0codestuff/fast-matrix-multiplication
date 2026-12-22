"""Complete parameter line for the remaining two-character four-line family."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_poly
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1634_exact_double_L_two_pivot_transport import ri
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 H=exact();rr=random.Random(63154380)
 D=json.loads(Path('FMM-A1698-higher-same-axis-rank6-rank4-char-checks.json').read_text())
 R=[]
 for J in D:
   if J['Wdim']!=4:continue
   h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
   M=[Mat([[int(H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for idx in range(8)]
   assert len(J['families'])==1;d=J['families'][0]
   P=sp.Matrix(d['projection']).applyfunc(sp.Rational)
   B=sp.Matrix(d['residual']).applyfunc(sp.Rational);assert B.shape==(2,5)
   E=B.nullspace();K=sp.Matrix.hstack(*E).T if E else sp.zeros(0,5)
   # Allowed W/R rays span B; its annihilator basis is K. Choose complement dual to B.
   W0,L0=B.gauss_jordan_solve(sp.eye(2));W0=W0.subs({v:0 for v in L0})
   W=sp.Matrix.hstack(W0,*B.nullspace());assert W.det()
   def at(v):return sum((Q(str(a))*m for a,m in zip(v,M)),Mat(9,9))
   fixed=[at(P*W[:,k])for k in range(2,5)];m0=at(P*W[:,1]);m1=at(-P*W[:,0])
   def V(t):return [m0+t*m1,*fixed]if t is not None else [m1,*fixed]
   def flat(Z,sd):
      if sd:Z=[A.transpose()for A in Z]
      return Mat([[v for A in Z for v in A.tolist()[j]]for j in range(9)])
   def certify(t,sd):
      X=flat(V(t),sd);pr=ri(X);pc=ri(X.transpose())
      if len(pr)<6:return None
      pr=pr[:6];pc=ri(Mat([[X[i,j]for i in range(9)]for j in pr]))[:6]
      assert len(pc)==6
      def at(t):
         A=flat(V(t),sd)
         return Mat([[A[i,j]for j in pr]for i in pc]).det()
      if t is None:return dict(side=sd,rows=pc,cols=pr,det=str(at(None)))
      P=fmpq_poly([0]);U=fmpq_poly([1]);degree=sum(i<9 for i in pr)
      for z in range(degree+1):
         t=Q(z);y=at(t)
         P+=((y-P(t))/U(t))*U;U*=fmpq_poly([-t,1])
      assert P and P(-7)==at(Q(-7))and P(-2)==at(Q(-2))
      return dict(side=sd,rows=pc,cols=pr,poly=list(map(str,P.coeffs()))),P
   g=None;polys=[]
   for i in range(10):
      u=rr.randint(1,1000);c0=certify(Q(u),i%2)
      if c0 is None:continue
      c0,F=c0;polys.append(c0);g=F if g is None else g.gcd(F)
      if g.degree()==0:break
   inf=certify(None,0)or certify(None,1)
   print(h,'gcd',g,'infinity',bool(inf),flush=True)
   R.append(dict(h=h,chars=d['chars'],reference_direction=fmt(P*W[:,1]),varying_direction=fmt(-P*W[:,0]),fixed=fmt(P*W[:,2:]),
                 charts=polys,gcd=list(map(str,g.coeffs()))if g is not None else None,infinity=inf))
 with Path('FMM-A1699-same-axis-five-line-parametric-flattenings.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
