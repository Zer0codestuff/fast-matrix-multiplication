"""Use minimal same-character packet rebasing to physically kill three atoms on paired axes."""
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
 H=exact();del H[(9,9,9)];rr=random.Random(63154310)
 R=[]
 for J in json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text()):
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),sp.zeros(8))
  N=con(J['f']);G=N.inv();X=[m*G for m in M]
  KL=read(J['left']['basis']);KR=read(J['right']['basis'])
  ch=[]
  for side in ('left','right'):
     P=KL if side=='left' else KR;W=[m.T for m in X]if side=='left' else X
     Y=[P.gauss_jordan_solve(m*P)[0]for m in W]
     V=next(Z.eigenvects()for Z in Y if len(Z.eigenvals())==2)
     ds={}
     for e,n,E in V:
        z=E[0];j=next(i for i in range(2)if z[i]);V=tuple((Z*z)[j]/z[j]for Z in Y)
        assert all(Z*z==v*z for Z,v in zip(Y,V))
        ds[V]=P*z
     ch.append(ds)
  assert len(ch[0])==len(ch[1])==2 and len(ch[0].keys()&ch[1].keys())==1
  for s in (0,1):
   K0=sp.Matrix.hstack(*(v for k,v in ch[0].items()if s==0 or k not in ch[1]))
   K1=sp.Matrix.hstack(*(v for k,v in ch[1].items()if s==1 or k not in ch[0]))
   L=sp.Matrix.hstack(*K1.T.nullspace()).T;P=sp.Matrix.hstack(*K0.T.nullspace())
   W=[L*m*P for m in X];sh=[9,L.rows,P.cols];q=6
   m0=[]
   def red(a):return int(a.p)*pow(int(a.q),-1,p)%p
   for A in W:m0.append(nmod_mat([[red(z)for z in q]for q in A.tolist()],p))
   def co(x,M,zero):return sum((a*m for a,m in zip(x,M)),zero)
   best=0;hits=[]
   for _ in range(500):
     f,u,v=[[rr.randint(-2,2)for _ in range(9)]for _ in range(3)]
     I=[[int(i==j) for j in range(6)]+[rr.randint(-3,3)] for i in range(6)]
     def mat(x,M,typ):
        U=co(x,M,typ(*sh[1:]))
        return typ(I)*U if sh[1]==7 else U*typ(I).transpose()
     typ=lambda *z:nmod_mat(*z,p)
     N0=mat(f,m0,typ);rr0=N0.rank();best=max(best,rr0)
     if rr0!=6:continue
     Y=mat(u,m0,typ)*N0.inv();Z=mat(v,m0,typ)*N0.inv()
     r=(Y*Z-Z*Y).rank()
     if r>4:
        N0=mat(f,W,sp.Matrix);Y=mat(u,W,sp.Matrix)*N0.inv();Z=mat(v,W,sp.Matrix)*N0.inv()
        K=Y*Z-Z*Y;assert K.rank()==r
        hits.append(dict(f=f,u=u,v=v,project=I,refdet=str(N0.det()),rank=r))
        break
   Z={(i,j,k):red(A[j,k])for i,A in enumerate(W)for j,k in it.product(range(sh[1]),range(sh[2]))if A[j,k]}
   K=[]
   for a in range(3):
     b,c=(a+1)%3,(a+2)%3
     for n in range(3,sh[a]+1):
        for d in range(1,n-1):
           atom=math.comb(n-1,d)
           if min(sh[b]*math.comb(n,d),sh[c]*math.comb(n,d+1))<=8*atom:continue
           for t in range(3):
              I=[[rr.randint(-2,2)for _ in range(sh[a])]for _ in range(n)]if n<sh[a] else [[int(i==j)for j in range(n)]for i in range(n)]
              rank=kshape(Z,a,I,d,sh)
              K.append(dict(a=a,n=n,d=d,rank=rank,atom=atom,projection=I))
              if n==sh[a] or rank>8*atom:break
   q=max(K,key=lambda x:x['rank']/x['atom'])
   out=dict(h=h,s=s,shape=sh,chars=[{str(tuple(map(str,k))):fmt(v)for k,v in d.items()}for d in ch],column_quot=fmt(L),row_quot=fmt(P),
           slices=[fmt(A)for A in W],max_slice_rank=best,comm_hits=hits,koszul_best=q)
   print(h,s,'shape',sh,'slice',best,'comm',hits,'koszul',q,flush=True)
   R.append(out)
 with Path('FMM-A1630-double-L-physical-pins.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
