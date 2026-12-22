"""Near-saturated common eigenchar obstruction for generic single-line quotients of C."""
from pathlib import Path
import itertools as it,json,random,math
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def mr(A):
 return nmod_mat([[int(z.p)*pow(int(z.q),-1,p)%p for z in r]for r in A.tolist()],p)
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7410290)
 R=[]
 for rec in json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text()):
  h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3];ref=rec['f']
  M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(9)]
  N=sum((z*m for z,m in zip(ref,M)),sp.zeros(9));G=N.inv();Z=[m*G for m in M]
  com=[A*B-B*A for A,B in it.combinations(Z,2)]
  left=sp.Matrix.hstack(*com).T.nullspace();right=sp.Matrix.vstack(*com).nullspace()
  assert len(left)==len(right)==2
  for side,bb in [('left',left),('right',right)]:
    B=sp.Matrix.hstack(*bb)
    E=[]
    for A in Z:
       W=A.T*B if side=='left' else A*B
       Q,X=B.gauss_jordan_solve(W);assert not X
       E.append(Q)
    assert all(A*B==B*A for A,B in it.combinations(E,2))
    eig=next(y.eigenvects()for y in E if len(y.eigenvals())==2)
    chars=[]
    for a,z,V in eig:
       assert z==1
       v0=V[0];j=next(i for i in range(2)if v0[i])
       lam=[(e*v0)[j]/v0[j]for e in E]
       assert all(e*v0==l*v0 for e,l in zip(E,lam))
       chars.append(lam)
    W=[]
    for q in range(10):
       x=[rr.randint(-2,2)for _ in range(9)]
       J=sp.Matrix(chars+[x]);assert J.rank()==3
       K=sp.Matrix.hstack(*J.nullspace()).T
       P=[sum((z*m for z,m in zip(f,Z)),sp.zeros(9))for f in K.tolist()]
       I=[i for i in range(9)if any(any(A[i,j]for j in range(9))for A in P)]
       S=[j for j in range(9)if any(any(A[i,j]for i in range(9))for A in P)]
       if side=='left':
          Y=sp.Matrix.hstack(*B.T.nullspace())
          I=list(range(7))
          P=[Y.gauss_jordan_solve(A)[0]for A in P]
       else:
          Y=sp.Matrix.hstack(*B.T.nullspace()).T
          S=list(range(7))
          P=[Y.T.gauss_jordan_solve(A.T)[0].T for A in P]
       shape=[6,len(I),len(S)]
       assert sorted(shape)==[6,7,9]
       coeff={(k,i,j):int(v.p)*pow(int(v.q),-1,p)%p for k,A in enumerate(P)for i,u in enumerate(I)for j,w in enumerate(S)if (v:=A[u,w])}
       best=None;trials=0
       for hd in range(3):
        for n in (3,4,5,6,7,8,9):
          if n>shape[hd]:continue
          for d in range(1,n-1):
             atom=math.comb(n-1,d);a,b=(hd+1)%3,(hd+2)%3
             if min(shape[a]*math.comb(n,d),shape[b]*math.comb(n,d+1))<=11*atom:continue
             for tr in range(5):
                P0=[[rr.randrange(p)for _ in range(shape[hd])]for _ in range(n)]
                rank=kshape(coeff,hd,P0,d,shape);trials+=1
                if best is None or rank*best['atom']>best['rank']*atom:best=dict(hd=hd,n=n,d=d,rank=rank,atom=atom,projection=P0)
                if rank>11*atom:break
       W.append(dict(x=x,best=best))
       print(h,side,q,[(k,v)for k,v in best.items()if k!='projection']if best else None,flush=True)
    R.append(dict(h=h,side=side,f=ref,chars=[list(map(str,g))for g in chars],tests=W))
 with Path('FMM-A1615-full-core-character-flags-and-generic-quotient-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
