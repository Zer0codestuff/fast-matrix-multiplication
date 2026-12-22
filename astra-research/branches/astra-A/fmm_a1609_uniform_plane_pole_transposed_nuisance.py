"""Recompute the affine first-coefficient invariance for all six plane probes."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq_mat,fmpq
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)];X=sp.symbols('p q r');R=[]
 A=json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())
 for d in A:
   h=d['axis'];ax=[h,(h+1)%3,(h+2)%3]
   M=[fmpq_mat([[int(H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
   def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
   assert all(d[k][8]==0 for k in ('f','u','v'))
   G=con(d['f']).inv();U,V=[con(d[k])*G for k in ('u','v')]
   def e0(i):return fmpq_mat([[int(j==8 and k==i)for k in range(9)]for j in range(9)])*G
   E=e0(8);QQ=[e0(i)for i in range(9)]
   def sub(A):return fmpq_mat([[A[i,j]for j in d['cols']]for i in d['rows']])
   checked=0;ok=[]
   for i,w0 in enumerate(d['witnesses']):
      w=w0['w'];Z=con(w)*G;F=sp.Poly(w0['first_octic'],*X);fail=0
      for p in range(9):
       for q in range(9-p):
          K=sub(p*(U*V-V*U)+q*(V*Z-Z*V)+(Z*U-U*Z))
          def update(E):return sub(q*(V*E-E*V)+(E*U-U*E))
          J=update(E);a,b=(K+J).det(),(K-J).det()
          x=fmpq(str(F.eval(dict(zip(X,(p,q,1))))))
          assert x==(a-b)/2
          for E0 in QQ:
             V0=K+update(E0)
             r=((V0+J).det()-(V0-J).det())/2
             checked+=1
             fail+=int(r!=x)
      print(h,i,'nonzero nuisance deviations',fail,flush=True)
      if not fail:ok.append(w)
   r=fmpq_mat([d[k]for k in ('f','u','v')]+ok).rank()
   print(h,'rank of nuisance-free probes plus fixed covectors',r,flush=True)
   R.append(dict(axis=h,rank=r,tests=checked,w_nuisance_free=ok))
 with Path('FMM-A1609-uniform-plane-pole-transposed-nuisance-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
