"""Necessary mixed A/B support masks when six quadric terms realize a two-eigenvalue pencil."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1747_small_core_pin_routes import fixed
from fmm_a1823_affine_near_block_koszul_robustness import rr
from fmm_a1850_secan_four_two_cuts_exact import residual
def schur(F,n):
 R,r=residual(F);k=n-r
 if k<0:return [sp.Integer(1)],['constant',r]
 if not k:return [z for z in R if z],['constant',r]
 for I in it.combinations(range(R.rows),k):
    for J in it.combinations(range(R.cols),k):
       M=R.extract(I,J)
       if any(z.free_symbols for z in M):continue
       d=M.det()
       if d:
          E=R-R[:,J]*M.inv()*R[I,:]
          return [sp.expand(z)for z in E if z],[r,list(I),list(J),str(d)]
 return None,None
def main():
 R=[]
 for T in json.loads(Path('FMM-A1849-secant-four-completion-obstruction-result.json').read_text()):
    A,B=[sp.Matrix(M).applyfunc(sp.Rational)for M in T['matrices']];d,e=T['sizes'];G=[range(d),range(d,d+e)]
    n,m=A.shape;P=[]
    for mode in ('both5','A6-extra0','A6-extra1','B6-extra0','B6-extra1'):
       if mode=='both5':Q=set(it.product(range(5),range(5)))
       else:
          g=int(mode[-1]);Q=set(it.product(G[1-g],G[1-g]))
          Q|=set(it.product(range(n),G[g]))if mode[0]=='A'else set(it.product(G[g],range(m)))
       X,Y=A.copy(),B.copy()
       for i,j in Q:X[i,j]=sp.Symbol('x%d_%d'%(i,j));Y[i,j]=sp.Symbol('y%d_%d'%(i,j))
       a,b=schur(X.row_join(Y),3);c,d0=schur(X.col_join(Y).T,3)
       e0=None
       if a or c:
          F=sp.groebner([*(a or []),*(c or [])],*sorted(X.free_symbols|Y.free_symbols,key=str));e0=list(map(str,F))
       print(T['E'],mode,'pivot',b,d0,'ideal',None if e0 is None else e0[:4],flush=True)
       P.append(dict(mask=mode,first=b,second=d0,ideal=e0))
    R.append(dict(E=T['E'],tests=P))
 with Path('FMM-A1851-six-regular-pencil-completion-masks-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
