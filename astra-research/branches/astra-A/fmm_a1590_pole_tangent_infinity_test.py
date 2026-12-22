"""Find out whether the exceptional direction at infinity hides every quadratic pole test."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
from fmm_a1570_cube_line_macaulay_small_zero_pencil import mac
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7415753);X=sp.symbols('p q r')
 B=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 R=[]
 for tar,S in B.items():
  t=int(tar)
  for d in S:
    h=d['held'];axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]
    Mm=[nmod_mat([[int(z)%p for z in r]for r in W.tolist()],p)for W in M]
    v=sp.Matrix(d['base_direction']);L=sp.eye(9)[:,8]
    EE=v*L.T if t==axes[1] else L*v.T;Em=nmod_mat([[int(z)%p for z in r]for r in EE.tolist()],p)
    def mat(f,mod=True):
       return sum(((z%p)*W for z,W in zip(f,Mm)),nmod_mat(9,9,p))if mod else sum((z*W for z,W in zip(f,M)),sp.zeros(9))
    out=[];tested=0
    for j in range(110):
      f,u,v,w=[[rr.randint(-2,2)for _ in range(9)]for _ in range(4)]
      f[-1]=u[-1]=v[-1]=0;w[-1]=1
      N=mat(f)
      if not N.det():continue
      G=N.inv();A,B,C=[mat(z)*G for z in (u,v,w)];E=Em*G
      K0=[A*B-B*A,B*C-C*B,C*A-A*C];J0=[nmod_mat(9,9,p),B*E-E*B,E*A-A*E]
      z=[rr.randrange(p)for _ in range(3)]
      K=sum((a*W for a,W in zip(z,K0)),nmod_mat(9,9,p));J=sum((a*W for a,W in zip(z,J0)),nmod_mat(9,9,p))
      W=K+J;cols=piv(W)
      if len(cols)<8:continue
      tested+=1
      ro=piv(nmod_mat([[int(W[i,j])for i in range(9)]for j in cols],p))
      def minor(W,i,j):return nmod_mat([[int(W[a,b])for b in j]for a in i],p).det()
      for ii,jj in it.product(it.combinations(ro,8),it.combinations(cols,8)):
         if (minor(K+J,ii,jj)+minor(K-J,ii,jj))/2==minor(K,ii,jj):continue
         G=mat(f,False).inv();A,B0,C=[mat(z,False)*G for z in (u,v,w)];E=EE*G
         K0=[A*B0-B0*A,B0*C-C*B0,C*A-A*C];J0=[sp.zeros(9),B0*E-E*B0,E*A-A*E]
         K=sum((a*W for a,W in zip(X,K0)),sp.zeros(9)).extract(ii,jj)
         J=sum((a*W for a,W in zip(X,J0)),sp.zeros(9)).extract(ii,jj)
         Kz=K.det(method='domain-ge')
         Q=sp.Poly(((K+J).det(method='domain-ge')+(K-J).det(method='domain-ge')-2*Kz)/2,*X,domain=sp.QQ)
         F=Q.clear_denoms()[1].primitive()[1]
         deg=[sp.Poly(t,*X).total_degree() for t,r in sp.factor_list(F.as_expr(),*X)[1]for _ in range(r)]
         r=nmod_mat([[z%p for z in w]for w in mac(F)],p).rank()
         out.append(dict(f=f,u=u,v=v,w=w,rows=ii,cols=jj,rank=r,deg=deg))
         break
      if len(out)>=5:break
    print(t,h,'tested',tested,[(z['rank'],z['deg'])for z in out],flush=True)
    R.append(dict(target=t,held=h,tested=tested,records=out))
 with Path('FMM-A1590-pole-tangent-infinity-test-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
