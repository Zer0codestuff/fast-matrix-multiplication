"""Rank11 saturation pins three characters; test resulting inverse-kernel 6 x 6 x 6."""
from pathlib import Path
import itertools as it,json,random,collections as co, math
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def fmt(A):return [[str(x) for x in r]for r in A.tolist()]
def read(A):return sp.Matrix(A).applyfunc(sp.Rational)
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(63154309)
 R=[]
 for J in json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text()):
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),sp.zeros(8))
  N=con(J['f']);G=N.inv();X=[m*G for m in M]
  KL=read(J['left']['basis']);KR=read(J['right']['basis'])
  chars=[]
  assert len(X)==9
  for side in ('left','right'):
     P=KL if side=='left' else KR;W=[m.T for m in X]if side=='left' else X
     Y=[P.gauss_jordan_solve(m*P)[0]for m in W]
     V=next(Z.eigenvects()for Z in Y if len(Z.eigenvals())==2)
     for e,n,E in V:
        z=E[0];j=next(i for i in range(2)if z[i]);V=tuple((Z*z)[j]/z[j]for Z in Y)
        assert all(Z*z==v*z for Z,v in zip(Y,V))
        if V not in chars:chars.append(V)
  assert len(chars)==3 and sp.Matrix(chars).rank()==3
  P=sp.Matrix.hstack(*sp.Matrix(chars).nullspace()).T
  Lo=sp.Matrix.hstack(*KL.T.nullspace());Ro=sp.Matrix.hstack(*KR.T.nullspace())
  assert Lo.cols==Ro.cols==P.rows==6
  W=[]
  for x in P.tolist():
     E=con(x)*G
     assert E*KR==sp.zeros(8,2) and KL.T*E==sp.zeros(2,8)
     W.append(Lo.gauss_jordan_solve(E)[0].T)
  W=[Ro.gauss_jordan_solve(A)[0].T for A in W]
  m0=[]
  def red(a):return int(a.p)*pow(int(a.q),-1,p)%p
  for A in W:m0.append(nmod_mat([[red(z)for z in q]for q in A.tolist()],p))
  def co(x,M,zero):return sum((a*m for a,m in zip(x,M)),zero)
  best=0;hits=[]
  for _ in range(500):
     f,u,v=[[rr.randint(-2,2)for _ in range(6)]for _ in range(3)]
     N0=co(f,m0,nmod_mat(6,6,p));rr0=N0.rank();best=max(best,rr0)
     if rr0!=6:continue
     Y=co(u,m0,nmod_mat(6,6,p))*N0.inv();Z=co(v,m0,nmod_mat(6,6,p))*N0.inv()
     r=(Y*Z-Z*Y).rank()
     if r>4:
        N0=co(f,W,sp.zeros(6));Y=co(u,W,sp.zeros(6))*N0.inv();Z=co(v,W,sp.zeros(6))*N0.inv()
        K=Y*Z-Z*Y;assert K.rank()==r
        hits.append(dict(f=f,u=u,v=v,refdet=str(N0.det()),rank=r))
        break
  Z={(i,j,k):red(A[j,k])for i,A in enumerate(W)for j,k in it.product(range(6),repeat=2)if A[j,k]}
  K=[]
  for a in range(3):
     for n in range(3,7):
        for d in range(1,n-1):
           atom=math.comb(n-1,d)
           if min(6*math.comb(n,d),6*math.comb(n,d+1))<=8*atom:continue
           for t in range(3):
              I=[[rr.randint(-2,2)for _ in range(6)]for _ in range(n)]if n<6 else [[int(i==j)for j in range(6)]for i in range(6)]
              rank=kshape(Z,a,I,d,[6]*3)
              K.append(dict(a=a,n=n,d=d,rank=rank,atom=atom,projection=I))
              if n==6 or rank>8*atom:break
  q=max(K,key=lambda x:x['rank']/x['atom'])
  out=dict(h=h,chars=[list(map(str,g))for g in chars],ann=fmt(P),left_image=fmt(Lo),right_image=fmt(Ro),
           slices=[fmt(A)for A in W],max_slice_rank=best,comm_hits=hits,koszul_best=q)
  print(h,'chars',out['chars'],'slice',best,'comm',hits,'koszul',q,flush=True)
  R.append(out)
 with Path('FMM-A1629-double-L-characters-core.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
