"""Repair exceptional contraction pencils with a new reference and a new 8-minor."""
import itertools as it
import sympy as sp,random,json,time
from pathlib import Path
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(74102955);X=sp.symbols('p q r')
 B=next(z for z in json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())if z['axis']==0)
 C=json.loads(Path('FMM-A1613-rational-seven-plane-family-result.json').read_text())[0]
 h=0;ax=[0,1,2];d=B;r=C['r']
 M=[sp.Matrix(9,9,lambda i,j:H.get((k,i,j),0))for k in range(9)]
 Mm=[nmod_mat([[int(z)%p for z in rr]for rr in V.tolist()],p)for V in M]
 L=sp.eye(9)[:,8];ee=L*L.T;Em=nmod_mat([[int(z)%p for z in rr]for rr in ee.tolist()],p)
 def sat(x):
  x=sp.Rational(x);return int(x.p)*pow(int(x.q),-1,p)%p
 def mat(f,mod=False):return sum(((sat(z)if mod else z)*W for z,W in zip(f,Mm if mod else M)),nmod_mat(9,9,p)if mod else sp.zeros(9))
 def test(F):
      if not F:return None
      fac=sp.factor_list(F,*X)[1]
      F0=next((v for v,k in fac if k==1 and sp.Poly(v,*X).total_degree()>=5),None)
      if F0 is None:return None
      Q=sp.Poly(F0,*X)
      if Q.total_degree()<5:return None
      for i,x in enumerate(X):
         _,y,z=X[i:]+X[:i]
         w=sp.Poly(Q.as_expr(),x)
         if w.degree() not in (1,2):continue
         U=[sp.Poly(a.subs(z,1),y)for a in w.all_coeffs()]
         g=sp.gcd_list([a.as_expr()for a in U])
         if sp.Poly(g,y).degree()!=0 or not w.LC().subs({z:0,y:1}):continue
         if w.degree()==1:return F0
         g=sp.Poly(sp.discriminant(w.as_expr().subs(z,1),x),y);fac=sp.factor_list(g.as_expr(),y)[1]
         if any(e%2 for _,e in fac):return F0
      return None
 R=[];start=time.monotonic()
 for z in [a['z']for a in C['checks']if a['rank']<9]:
   limit=min(start+105,time.monotonic()+15)
   z=sp.Rational(z)
   v0=[a+z*b for a,b in zip(d['v'],r)];base=sp.Matrix([d['f'],d['u'],v0])
   assert base.rank()==3
   bank=base;hits=[];cnt=0;rank8=0
   for k in range(220):
      if time.monotonic()>limit:break
      if k<6:F,U,V=base.tolist();w=d['witnesses'][k]['w']
      else:
         P=sp.Matrix([[rr.randint(-2,2)for _ in range(3)]for _ in range(3)])
         if not P.det():continue
         F,U,V=(P*base).tolist();w=[rr.randint(-2,2)for _ in range(8)]+[1]
      K0=bank.col_join(sp.Matrix([w]))
      if K0.rank()==bank.rank():continue
      N=mat(F,True)
      if not N.det():continue
      G=N.inv();A,B0,C0=[mat(z0,True)*G for z0 in (U,V,w)];E=Em*G
      D0=[A*B0-B0*A,B0*C0-C0*B0,C0*A-A*C0];D1=[nmod_mat(9,9,p),B0*E-E*B0,E*A-A*E]
      z0=[rr.randrange(p)for _ in range(3)]
      K=sum((a*W for a,W in zip(z0,D0)),nmod_mat(9,9,p));J=sum((a*W for a,W in zip(z0,D1)),nmod_mat(9,9,p))
      M0=K+J;co=piv(M0)
      cnt+=1
      if len(co)<8:continue
      rank8+=1
      ro=piv(nmod_mat([[int(M0[i,j])for i in range(9)]for j in co],p))
      N0=mat(F);G=N0.inv();A,B0,C0=[mat(z0)*G for z0 in (U,V,w)];E=ee*G
      D0=[A*B0-B0*A,B0*C0-C0*B0,C0*A-A*C0];D1=[sp.zeros(9),B0*E-E*B0,E*A-A*E]
      X0=sum((a*W for a,W in zip(X,D0)),sp.zeros(9));X1=sum((a*W for a,W in zip(X,D1)),sp.zeros(9))
      for ii,jj in it.product(it.combinations(ro,8),it.combinations(co,8)):
         K=X0.extract(ii,jj);J=X1.extract(ii,jj)
         if K.det(method='domain-ge'):continue
         S=(K+J).det(method='domain-ge');T=(K-J).det(method='domain-ge')
         if S+T:continue
         test0=test(S)
         if test0 is None:continue
         bank=K0;hits.append(dict(f=list(map(str,F)),u=list(map(str,U)),v=list(map(str,V)),w=w,rows=ii,cols=jj,irred=str(test0)))
         break
      if bank.rank()==9:break
   R.append(dict(z=str(z),visited=cnt,rank8=rank8,rank=bank.rank(),hits=hits))
   print('z',z,'visited',cnt,'rank8',rank8,'basis rank',bank.rank(),flush=True)
 with Path('FMM-A1616-seven-plane-exceptional-minor-repair-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
