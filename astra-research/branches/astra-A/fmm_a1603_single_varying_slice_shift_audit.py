"""Leading quadratic pole when the formerly regular nuisance has nonzero basepoint."""
import itertools as it,json,random
import sympy as sp
from pathlib import Path
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1570_cube_line_macaulay_small_zero_pencil import mac
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7415753);X=sp.symbols('p q r')
 B=json.loads(Path('FMM-A1602-infinite-pole-single-varying-slice-api-result.json').read_text())
 R=[]
 for rec in B:
    h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3];d=next(A for A in rec['records']if sorted(A['deg'])==[1,1,1,5])
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
    L=sp.eye(9)[:,8];M.append(sp.Matrix(9,9,lambda i,j:H.get(tuple((8,i,j)[ax.index(a)]for a in range(3)),0)))
    def mat(f):return sum((z*W for z,W in zip(f,M)),sp.zeros(9))
    G=mat(d['f']).inv();E=L*L.T*G
    A0,B0,C0=[mat(d[k])*G for k in ('u','v','w')]
    sv=[d[k][8]for k in ('u','v','w')]
    for j in range(8):
      c=sp.Matrix([rr.randint(-2,2)for _ in range(9)])
      U=c*L.T*G;A,B1,C=[Z+a*U for Z,a in zip((A0,B0,C0),sv)]
      K0=[A*B1-B1*A,B1*C-C*B1,C*A-A*C];J0=[sp.zeros(9),B1*E-E*B1,E*A-A*E]
      ii=d['rows'];jj=d['cols']
      K=sum((a*W for a,W in zip(X,K0)),sp.zeros(9)).extract(ii,jj)
      J=sum((a*W for a,W in zip(X,J0)),sp.zeros(9)).extract(ii,jj)
      zp=(K+J).det(method='domain-ge');zn=(K-J).det(method='domain-ge')
      Q=sp.Poly((zp+zn-2*K.det(method='domain-ge'))/2,*X,domain=sp.QQ)
      F1=sp.Poly((zp-zn)/2,*X,domain=sp.QQ)
      out=dict(h=h,j=j,c=list(map(int,c)),F2zero=not Q)
      for q,s in [(Q,'Q'),(F1,'F1')]:
        if not q:continue
        F=q.clear_denoms()[1].primitive()[1]
        fac=sp.factor_list(F.as_expr(),*X)[1]
        deg=[sp.Poly(t,*X).total_degree() for t,r in fac for _ in range(r)]
        r=nmod_mat([[z%p for z in w]for w in mac(F)],p).rank()
        out[s]=dict(rank=r,deg=deg,poly=str(F.as_expr()))
      R.append(out)
      print(h,j,'F2zero',not Q,[(s,out[s]['rank'],out[s]['deg'])for s in ('Q','F1')if s in out],flush=True)
 with Path('FMM-A1603-single-varying-slice-shift-audit-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
