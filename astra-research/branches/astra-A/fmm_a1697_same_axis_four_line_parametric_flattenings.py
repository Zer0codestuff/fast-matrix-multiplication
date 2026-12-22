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
 D=json.loads(Path('FMM-A1695-same-axis-four-line-exceptional-rank7-pilot.json').read_text())
 R=[]
 for J in D:
   h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
   M=[Mat([[int(H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for idx in range(8)]
   assert len(J['families'])==1;d=J['families'][0]
   C=sp.Matrix(d['characters']).applyfunc(sp.Rational);U=sp.Matrix(d['basis']).applyfunc(sp.Rational);P=sp.Matrix.hstack(*C.nullspace())
   B=U*P;A,L=B.gauss_jordan_solve(sp.eye(2));A=A.subs({v:0 for v in L});W=sp.Matrix.hstack(A,*B.nullspace())
   def at(v):return sum((Q(str(a))*m for a,m in zip(v,M)),Mat(9,9))
   fixed=[at(P*W[:,k])for k in range(2,6)];m0=at(P*W[:,1]);m1=at(-P*W[:,0])
   def V(t):return [m0+t*m1,*fixed]if t is not None else [m1,*fixed]
   def flat(Z,sd):
      if sd:Z=[A.transpose()for A in Z]
      return Mat([[v for A in Z for v in A.tolist()[j]]for j in range(9)])
   def certify(t,sd):
      X=flat(V(t),sd);pr=ri(X);pc=ri(X.transpose())
      if len(pr)<8:return None
      pr=pr[:8];pc=ri(Mat([[X[i,j]for i in range(9)]for j in pr]))[:8]
      assert len(pc)==8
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
   R.append(dict(h=h,char=d['chars'],reference_direction=fmt(P*W[:,1]),varying_direction=fmt(-P*W[:,0]),fixed=fmt(P*W[:,2:]),
                 charts=polys,gcd=list(map(str,g.coeffs()))if g is not None else None,infinity=inf))
 with Path('FMM-A1697-same-axis-four-line-parametric-flattenings.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
