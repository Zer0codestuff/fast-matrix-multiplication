"""Recompute the 18 held-axis witnesses by exact numeric grid evaluation."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq_mat,fmpq
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)];X=sp.symbols('p q r');R=[]
 A=json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 for d in A:
   h=d['axis'];ax=[h,(h+1)%3,(h+2)%3];v=D[str(h)][0]['base_direction']
   M=[fmpq_mat([[int(H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
   def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
   assert all(d[k][8]==sum(a*b for a,b in zip(d[k],v))==0 for k in ('f','u','v'))
   N=con(d['f']);G=N.inv();U,V=[con(d[k])*G for k in ('u','v')]
   E=fmpq_mat([[int(i==j==8)for j in range(9)]for i in range(9)])*G
   W=[]
   for w0 in d['witnesses']:
      w=w0['w'];Z=con(w)*G;F=sp.Poly(w0['first_octic'],*X)
      for p in range(9):
       for q in range(9-p):
          K=p*(U*V-V*U)+q*(V*Z-Z*V)+(Z*U-U*Z)
          J=q*(V*E-E*V)+(E*U-U*E)
          def det(A):return fmpq_mat([[A[i,j]for j in d['cols']]for i in d['rows']]).det()
          a,b,c=det(K+J),det(K-J),det(K)
          assert not c and a+b==0 and a==fmpq(str(F.eval(dict(zip(X,(p,q,1))))))
      q5=sp.Poly(w0['quintic'],*X);x,y,z=X;coeff=sp.Poly(q5.as_expr(),x)
      # Verify quotient and discriminant from the recorded quintic, not raw printed factors.
      q3,r=F.div(q5);assert r.is_zero and q3.total_degree()==3
      assert coeff.degree()==2 and coeff.LC().subs(z,0)!=0
      gc=sp.Poly(sp.gcd_list([a.subs(z,1)for a in coeff.all_coeffs()]),y)
      disc=sp.Poly(sp.discriminant(coeff.as_expr().subs(z,1),x),y)
      assert gc.degree()==0 and disc.degree()==8 and disc.gcd(disc.diff()).degree()==0
      W.append(w)
   r=fmpq_mat([d[k]for k in ('f','u','v')]+W).rank()
   assert r==9
   R.append(dict(axis=h,rank=r,samples=45*len(W),reference_det=str(N.det())))
 print(R)
 with Path('FMM-A1607-boundary-large-plane-exact-replay-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
