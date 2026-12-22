"""Reconstruct the exact universal bordered-determinant residual bilinear forms."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def read(A):return Mat([[Q(v)for v in z]for z in A])
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(63144198)
 rec=json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text())
 R=[]
 for J in rec:
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[Mat([[int(H.get(tuple((idx if r==h else i if r==a else j)for r in range(3)),0))for j in range(n)]for i in range(n)])for idx in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),Mat(n,n))
  N=con(J['f']);G=N.inv();Z=[m*G for m in M]
  for side in ('left','right'):
    W=Z if side=='left' else [m.transpose()for m in Z]
    K=read(J[side]['basis']);R0=read(J['right'if side=='left'else 'left']['basis'])
    # In a generic sample of the two commuting restrictions, choose actual eigenvectors.
    def eig(K,V):
       A=sp.Matrix(fmt(K)).applyfunc(sp.Rational)
       X=[A.gauss_jordan_solve(sp.Matrix(fmt(m)).applyfunc(sp.Rational)*A)[0]for m in V]
       S=next(m.eigenvects()for m in X if len(m.eigenvals())==2)
       assert len(S)==2
       B=sp.Matrix.hstack(*(A*z[0]for e,n,z in S))
       assert all(B.gauss_jordan_solve(sp.Matrix(fmt(m)).applyfunc(sp.Rational)*B)[0].is_diagonal()for m in V)
       return Mat([[Q(str(v))for v in row]for row in B.tolist()])
    L=eig(K,[m.transpose()for m in W]).transpose();E=eig(R0,W)
    def at(v,w):return sum((a*m for a,m in zip(v,w)),Mat(8,8))
    def nz(T):return all(T.entries())
    def vec():return [rr.randint(-30,30)for _ in range(8)]
    def cert(v,w):
       A,B=[at(t,W)for t in (v,w)];D=A*B-B*A
       if D.rank()!=6:return None
       assert not any((L*D).entries()+(D*E).entries())
       Rb=Eb=None
       for _ in range(100):
          rc=[Mat([[x]for x in vec()])for _ in range(8)]
          lc=[Mat([vec()])for _ in range(8)]
          if not all(nz(L*r)for r in rc)or not all(nz(l*E)for l in lc):continue
          if not all((l*r)[0,0]for l,r in it.product(lc,rc)):continue
          Rb=Mat([[r[i,0]for r in rc]for i in range(8)])
          Eb=Mat([[l[0,i]for i in range(8)]for l in lc])
          if Rb.det() and Eb.det():break
       else:raise RuntimeError('basis')
       def value(l,r):
          d=(l*r)[0,0];A0=d*D-(A*r)*(l*B)+(B*r)*(l*A)
          U=Mat([[A0[i,j]if i<8 and j<8 else r[i,0] if i<8 else l[0,j] if j<8 else Q(0)for j in range(9)]for i in range(9)])
          den=d**5
          for v0 in (L*r).entries()+(l*E).entries():den*=v0
          assert den
          return U.det()/den
       V=Mat([[value(l,r)for r in rc]for l in lc]);T=Eb.inv()*V*Rb.inv()
       for _ in range(10):
          l=Mat([vec()]);r=Mat([[x]for x in vec()])
          if (l*r)[0,0] and nz(L*r)and nz(l*E):assert (l*T*r)[0,0]==value(l,r)
       return dict(u=v,v=w,R=fmt(Rb),ell=fmt(Eb),form=fmt(T),rank=T.rank())
    out=[];P=[]
    for i in range(8):
       u,v=[J[x]for x in ('u','v')]if i==0 else [[rr.randint(-2,2)for _ in range(9)]for _ in range(2)]
       S=cert(u,v)
       if S is None:continue
       out.append(S);P+=read(S['form']).tolist()
       rank=Mat(P).rank()
       if rank==8:break
       if any(Mat(P+[[L[j,i]for i in range(8)]]).rank()==rank for j in range(2)):break
    print(h,side,'ranks',[t['rank']for t in out],'joint',rank,'left',fmt(L),'right',fmt(E),flush=True)
    R.append(dict(h=h,side=side,f=J['f'],left=fmt(L),right=fmt(E),joint=rank,tests=out,kernel_forces=[j for j in range(2)if Mat(P+[[L[j,i]for i in range(8)]]).rank()==rank]))
 with Path('FMM-A1646-exact-third-ray-bilinear-obstruction.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
