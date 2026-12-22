"""Finite/reduced exceptional strata for rank<=7 after L plus a 3-plane in one mode."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def can(A):
 M,c=A.rref();return M[:len(c),:]
def ks(X):return sp.Matrix.hstack(*X.nullspace()).T if X.nullspace()else sp.zeros(0,X.cols)
def main():
 H=exact()
 F=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 R=[]
 for J in F:
   h=J['axis'];ax=[h,(h+1)%3,(h+2)%3]
   A=[sp.Matrix(9,9,lambda i,j:H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for idx in range(8)]
   N=sum((a*m for a,m in zip(J['source']['reference'],A)),sp.zeros(9));B=sp.Matrix(J['flags_basis']).applyfunc(sp.Rational)
   Z=[B.inv()*M*N.inv()*B for M in A];P=set(map(tuple,J['support_offdiag']))
   C=[sp.Matrix([[a[i,i]for a in Z]])for i in range(9)]
   tri={};dep=[]
   for I in it.combinations(range(9),3):
      W=can(sp.Matrix.vstack(*(C[i]for i in I)))
      if W.rows<3:dep.append(I);continue
      tri[tuple(W)]=fmt(W)
   out=[]
   for i,j in it.combinations(range(9),2):
      W=can(C[i].col_join(C[j]));assert W.rows==2
      if sum(W.col_join(z).rank()==2 for z in C)>2:continue
      T=sp.Matrix.hstack(*W.nullspace());assert T.cols==6
      P0={(a,b)for a,b in P if i not in (a,b) and j not in (a,b)}
      G=[(a,b)for a,b in P0 if not any((a,k)in P0 and (k,b)in P0 for k in range(9))]
      L=[]
      for a,b in G:
         Z0=can(sp.Matrix.vstack(C[a],C[b],sp.Matrix([[m[a,b]for m in Z]]))*T)
         if Z0.rows==3:L.append(Z0)
      X=ks(sp.Matrix.vstack(*(ks(X0)for X0 in L)))if L else sp.eye(6)
      if X.rows:
         out.append(dict(chars=[i,j],covers=len(G),constraining_covers=len(L),residual=fmt(X),projection=fmt(T)))
   print(h,'three-char planes',len(tri),'dependent triples',dep,'two-char residual',dict(co.Counter(len(d['residual'])for d in out)),flush=True)
   R.append(dict(h=h,dependent=dep,three_char=list(tri.values()),pair_residual=out))
 with Path('FMM-A1694-three-plane-same-axis-rank7-cover-reduction.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
