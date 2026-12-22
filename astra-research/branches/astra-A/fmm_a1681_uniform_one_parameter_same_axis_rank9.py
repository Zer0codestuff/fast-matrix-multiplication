"""Exact univariate rank-nine exclusions throughout each exceptional plane family."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_poly, nmod_mat as Mod
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def main():
 H=exact();rr=random.Random(63154390)
 D=json.loads(Path('FMM-A1679-char-ray-second-direction-cover-arrangement.json').read_text())
 R=[]
 for J in D:
   h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
   M=[Mat([[int(H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for idx in range(8)]
   def at(f,M,matrix=Mat,n=9):return sum((a*m for a,m in zip(f,M)),matrix(n,n))
   fam=[a for a in J['char_cases']if any(len(v)==2 for v in a['exceptional'])];assert len(fam)==1;d=fam[0];k=d['char']
   from fmm_a1646_exact_third_ray_bilinear_obstruction import fmt
   flags=json.loads(Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').read_text())[h]
   c=sp.Matrix([flags['char_vectors'][k]]).applyfunc(sp.Rational)
   P=sp.Matrix(d['project']).applyfunc(sp.Rational)
   basis=next(sp.Matrix(X).applyfunc(sp.Rational)for X in d['exceptional']if len(X)==2)
   # Basis e0,e1 of span(u,v)^dual + five common-annihilating directions.
   A,B=basis.gauss_jordan_solve(sp.eye(2))
   A=A.subs({x:0 for x in B});W=sp.Matrix.hstack(A,*basis.nullspace());assert W.det()
   const=[];lin=[]
   for j in range(6):
      v0=P*(W[:,1] if j==0 else W[:,j+1]);v1=P*(-W[:,0] if j==0 else sp.zeros(7,1))
      const.append(at([Q(str(z))for z in v0],M));lin.append(at([Q(str(z))for z in v1],M))
   def mod(q):return int(q.numerator)*pow(int(q.denominator),-1,p)%p
   def typ(*z):return Mod(*z,p)
   def conv(A):return typ([[mod(v)for v in r]for r in A.tolist()])
   C0=[conv(A)for A in const];C1=[conv(A)for A in lin]
   def value(t):
      return [a+t*b for a,b in zip(C0,C1)]if t is not None else [C1[0],*C0[1:]]
   def candidate(t,n):
      V=value(t)
      for _ in range(45):
         f,u,v=[[rr.randint(-2,2)for _ in range(6)]for _ in range(3)]
         raw=at(f,V,typ)
         cc=piv(raw)
         if len(cc)<n:continue
         cc=cc[:n];rc=piv(typ([[int(raw[i,j])for i in range(9)]for j in cc]))[:n]
         P0=[[int(i==j) for j in range(9)]for i in rc]
         Q0=[[int(i==j) for j in cc]for i in range(9)]
         L=typ(P0);Q1=typ(Q0)
         N=L*raw*Q1;assert N.det()
         G=N.inv();A,B=[L*at(x,V,typ)*Q1 for x in (u,v)]
         K=A*G*B-B*G*A;cv=piv(K);size=2*(9-n)+1
         if len(cv)<size:continue
         cv=cv[:size];rv=piv(typ([[int(K[i,j])for i in range(n)]for j in cv]))[:size]
         return dict(n=n,f=f,u=u,v=v,P=P0,Q=Q0,rows=rv,cols=cv,t=t)
   def numeric(D,s0,implicit=False):
      n=D['n'];L=Mat(D['P']);Q1=Mat(D['Q'])
      V=[A+s0*B for A,B in zip(const,lin)]if s0 is not None else [lin[0],*const[1:]]
      A,B,G=[L*at(D[k],V)*Q1 for k in ('u','v','f')]
      d=G.det()
      if not d:return None
      Gi=G.inv();W0=A*Gi*B-B*Gi*A
      K=Mat([[W0[i,j]for j in D['cols']]for i in D['rows']])
      return d**(len(D['rows'])+1)*K.det()
   def poly(D):
      n=D['n'];s=len(D['rows']);degree=n+n*s
      T=fmpq_poly([0]);U=fmpq_poly([1]);count=0
      for u in range(degree*2+10):
         t=Q(u);y=numeric(D,t)
         if y is None:continue
         T+=((y-T(t))/U(t))*U;U*=fmpq_poly([-t,1]);count+=1
         if count==degree+1:break
      assert count==degree+1 and T.degree()<=degree
      for u in (-7,-2,-1):
        v=numeric(D,Q(u))
        if v is not None:assert v==T(u)
      assert T and T(D['t'])
      return T
   cand=[]
   g=None
   for trial in range(12):
      t=rr.randint(1,1000);c0=None
      for n in (8,7,9):
         c0=candidate(t,n)
         if c0:break
      if not c0:continue
      q=poly(c0);g=q if g is None else g.gcd(q)
      cand.append(dict(c0,poly=list(map(str,q.coeffs()))))
      if g.degree()==0:break
   inf=None
   for n in (8,7,9):
      inf=candidate(None,n)
      if inf:
         d0=numeric(inf,None);assert d0
         inf['exact_minor_times_det']=str(d0);break
   print(h,k,'charts',len(cand),'gcd',g,'infinity',bool(inf),flush=True)
   R.append(dict(h=h,char=k,reference_direction=fmt(P*W[:,1]),varying_direction=fmt(-P*W[:,0]),fixed=fmt(P*W[:,2:]),
                 charts=cand,gcd=list(map(str,g.coeffs())) if g is not None else None,infinity=inf))
 with Path('FMM-A1681-uniform-one-parameter-same-axis-rank9.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
