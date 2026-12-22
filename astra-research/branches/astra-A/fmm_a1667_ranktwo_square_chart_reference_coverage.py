"""Find an invertible chart for every ray in each rank-two correction patch."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat as Mat,nmod_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def build(J):
 H=exact();h,m=J['h'],J['m'];ax=[m,h,3-h-m]
 return [sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
def affine(forms,phi):
 B=sp.Matrix(forms+[phi]);u,V=B.gauss_jordan_solve(sp.Matrix([0,0,1]));z=u.subs({x:0 for x in V})
 return sp.Matrix.hstack(z,*B.nullspace())
def mons(d,z):
 return [tuple(t.count(j)for j in range(z))for k in range(d+1)for t in it.combinations_with_replacement(range(z),k)]
def main():
 D=json.loads(Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').read_text())
 X=nmod_mpoly_ctx.get(tuple('x'+str(i)for i in range(5)),p);Z=X.gens()
 cols=mons(2,5);assert len(cols)==21
 R=[]
 for J in D:
  A=build(J);rr=random.Random(6311730+J['i'])
  def mod(Q):
    Q=sp.Rational(Q);return int(Q.p)*pow(int(Q.q),-1,p)%p
  N=[Mat([[mod(a)for a in row]for row in M.tolist()],p)for M in A]
  def at(v,W,m=8,n=8):return sum((a*m for a,m in zip(v,W)),Mat(m,n,p))
  for j,S in enumerate(J['slots']):
     phi=S['phi'];R0=affine(J['forms'],phi)
     W=[[mod(a)for a in row]for row in R0.tolist()]
     def evaluate(v):
        u=[sum(a*b for a,b in zip(v,r))%p for r in zip(*W)]
        return u[0]+sum(a*z for a,z in zip(u[1:],Z))
     K=[]
     for _ in range(10):
        f=[rr.randint(-2,2)for _ in range(8)];M0=at(f,N,9);cols0=piv(M0)
        if len(cols0)==8:break
     else:raise RuntimeError('no invertible after projecting')
     rows=piv(M0.transpose());assert len(rows)==8
     P0=[[int(j==k)if j in rows else rr.randint(-3,3)for j in range(9)]for k in rows]
     Pm=Mat(P0,p);M=[Pm*A0 for A0 in N];Y=at(phi,M)
     for tr in range(80):
        f=[rr.randint(-2,2)for _ in range(8)]
        F=at(f,M)
        if not F.det():continue
        G=Y*F.inv()
        u=evaluate(f);a=-int(G.trace()) if hasattr(G,'trace')else -sum(int(G[j,j])for j in range(8))
        b=sum(int(G[j,j])*int(G[k,k])-int(G[j,k])*int(G[k,j])for j,k in it.combinations(range(8),2))
        Q=1+a*u+b*u*u
        d=Q.to_dict();z=[int(d.get(i,0))for i in cols]
        K.append(z)
     rank=Mat(K,p).rank();ann=Mat(K+[[1]+[0]*20],p).rank()
     print(J['i'],j,'rank',rank,'fixed-chart coverage',ann==rank,'corr rank',Y.rank(),flush=True)
     R.append(dict(i=J['i'],j=j,rank=rank,coverage=ann==rank,projection=P0))
 with Path('FMM-A1667-ranktwo-square-chart-reference-coverage.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
