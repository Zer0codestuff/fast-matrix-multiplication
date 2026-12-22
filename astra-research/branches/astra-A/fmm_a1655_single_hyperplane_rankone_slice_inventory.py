"""Find fixed rank-one correction slices in one-hyperplane reserved core."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 H=exact();p=1009
 D=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
 R=[]
 for J in D:
  h,m=J['h'],J['mode'];j0=3-h-m;ax=[m,h,j0]
  MM=[sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
  def con(f,M=MM,n=9):return sum((a*m for a,m in zip(f,M)),sp.zeros(n,8))
  for j,ff in enumerate(J['forms']):
   O=con(ff);assert O.rank()==1;X=O.columnspace()[0]
   P=sp.Matrix.hstack(*X.T.nullspace()).T;M=[P*A for A in MM]
   assert not any(con(ff,M,8))
   ZZ=[nmod_mat([[int(z.p)*pow(int(z.q),-1,p)%p for z in v]for v in A.tolist()],p)for A in M]
   rank1=[];seen=set()
   for k in range(1,5):
    for I in it.combinations(range(8),k):
     for coef in it.product([-1,1],repeat=k-1):
      f=[0]*8
      for i,z in zip(I,(1,*coef)):f[i]=z
      z=sum((a*Z for a,Z in zip(f,ZZ)),nmod_mat(8,8,p))
      if z.rank()!=1:continue
      A0=con(f,M,8)
      if A0.rank()!=1:continue
      A0=A0/next(u for u in A0 if u)
      if tuple(A0) in seen:continue
      seen.add(tuple(A0))
      rank1.append(dict(f=f,rank1=fmt(A0)))
   z=sp.Matrix([ff]+[D['f']for D in rank1]).rank()
   print(h,m,j,len(rank1),'span modulo f',z-1,[t['f']for t in rank1],flush=True)
   R.append(dict(h=h,m=m,j=j,hyperplane=ff,remove_ray=fmt(X),projection=fmt(P),slice_basis=[fmt(A)for A in M],rankone=rank1,correction_span=z-1))
 with Path('FMM-A1655-single-hyperplane-rankone-slice-inventory.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
