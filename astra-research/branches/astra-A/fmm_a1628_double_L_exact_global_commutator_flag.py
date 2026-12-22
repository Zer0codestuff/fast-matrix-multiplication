"""Find global fixed supports without assuming split rational simultaneous triangularization."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def columns(L,n):return sp.Matrix.hstack(*L)if L else sp.zeros(n,0)
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(63135039)
 R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;n=8
  M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
  for tr in range(60):
    f,u,v=[[rr.randint(-2,2)for _ in range(9)]for _ in range(3)]
    def co(f):return sum((a*m for a,m in zip(f,M)),sp.zeros(8))
    N=co(f)
    if not N.det():continue
    U=N.inv();X=[m*U for m in M];A=co(u)*U;B=co(v)*U;K=A*B-B*A
    if K.rank()!=6:continue
    com=[P*Q-Q*P for P,Q in it.combinations(X,2)]
    KL=columns(sp.Matrix.hstack(*com).T.nullspace(),8)
    KR=columns(sp.Matrix.vstack(*com).nullspace(),8)
    def fmt(M):return [[str(v)for v in r]for r in M.tolist()]
    def evt(K,ps):
       d=K.cols
       hist=[sp.Matrix.hstack(K,W*K).rank()-d for W in ps]
       if any(hist):return dict(rank=d,invariance_excess=hist,basis=fmt(K))
       X=[K.gauss_jordan_solve(W*K)[0]for W in ps]
       return dict(rank=d,invariance_excess=hist,basis=fmt(K),operators=[fmt(M)for M in X],
                   commutation=all(P*Q==Q*P for P,Q in it.combinations(X,2)))
    out=dict(h=h,f=f,u=u,v=v,refdet=str(N.det()),pairing=fmt(KL.T*KR),left=evt(KL,[m.T for m in X]),right=evt(KR,X));print(out,flush=True)
    R.append(out);break
 with Path('FMM-A1628-double-L-exact-global-commutator-flag.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
