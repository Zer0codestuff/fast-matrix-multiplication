"""Leading balanced test at the exceptional point with the moving factor as held axis."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1570_cube_line_macaulay_small_zero_pencil import mac
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7415753);X=sp.symbols('p q r')
 B=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 R=[]
 for tar,S in B.items():
    h=int(tar);axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]
    d=sp.Matrix(S[0]['base_direction']);L=sp.eye(9)[:,8];ee=L*L.T
    i0=next(i for i in range(9)if d[i])
    assert abs(d[i0])==1
    def move(z,t0):
       z[i0]+=(t0-sum(z[i]*d[i]for i in range(9)))*d[i0];return list(map(int,z))
    def mat(f):return sum((z*W for z,W in zip(f,M)),sp.zeros(9))
    out=[]
    for j in range(110):
      f,u,v,w=[move([rr.randint(-2,2)for _ in range(9)],int(i==3))for i in range(4)]
      f[8]=u[8]=v[8]=0;w[8]=1
      N=mat(f)
      if not N.det():continue
      G=N.inv();A,B0,C=[mat(z)*G for z in (u,v,w)];E=ee*G
      K0=[A*B0-B0*A,B0*C-C*B0,C*A-A*C];J0=[sp.zeros(9),B0*E-E*B0,E*A-A*E]
      U=sum(K0+J0,sp.zeros(9));cols=U.rref()[1];rows=U[:,list(cols)].T.rref()[1]
      if len(cols)<8:continue
      ii=list(rows[:8]);jj=list(cols[:8])
      K=sum((a*W for a,W in zip(X,K0)),sp.zeros(9)).extract(ii,jj)
      J=sum((a*W for a,W in zip(X,J0)),sp.zeros(9)).extract(ii,jj)
      Kz=K.det(method='domain-ge')
      Q=sp.Poly(((K+J).det(method='domain-ge')+(K-J).det(method='domain-ge')-2*Kz)/2,*X,domain=sp.QQ)
      F1=sp.Poly(((K+J).det(method='domain-ge')-(K-J).det(method='domain-ge'))/2,*X,domain=sp.QQ)
      if not F1:continue
      F=F1.clear_denoms()[1].primitive()[1]
      R0=(X[0]*(v[8]*(A*E-E*A)+u[8]*(E*B0-B0*E))+X[1]*(w[8]*(B0*E-E*B0)+v[8]*(E*C-C*E))+X[2]*(u[8]*(C*E-E*C)+w[8]*(E*A-A*E))).extract(ii,jj)
      G1=sp.Poly(((K+R0+J).det(method='domain-ge')-(K+R0-J).det(method='domain-ge'))/2,*X,domain=sp.QQ)
      G2=G1-F1
      g=F1.gcd(G1).monic()
      deg=[sp.Poly(t,*X).total_degree() for t,r in sp.factor_list(F.as_expr(),*X)[1]for _ in range(r)]
      r=nmod_mat([[z%p for z in w]for w in mac(F)],p).rank()
      out.append(dict(f=f,u=u,v=v,w=w,rows=ii,cols=jj,rank=r,deg=deg,quadratic_zero=not Q,poly=str(F1.as_expr()),derivative_rho=str(G2.as_expr()),gcd=str(g.as_expr()),gcd_deg=g.total_degree()))
      print(h,j,r,deg,"common",g.total_degree(),flush=True)
      if len(out)>=5 or r>=105:break
    R.append(dict(axis=h,records=out))
 with Path('FMM-A1602-infinite-pole-single-varying-slice-api-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
