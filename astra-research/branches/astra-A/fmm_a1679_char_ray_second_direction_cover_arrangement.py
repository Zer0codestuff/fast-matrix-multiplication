"""Finite projective arrangement for planes W containing one diagonal character."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def intersect(A,B):
 if not A.rows or not B.rows:return sp.zeros(0,A.cols)
 N=[r.T for X in (A,B)for r in X.nullspace()]
 Q=sp.Matrix.vstack(*N).nullspace()if N else list(sp.eye(A.cols).columnspace())
 return sp.Matrix.vstack(*(a.T for a in Q))if Q else sp.zeros(0,A.cols)
def canon(A):
 M,c=A.rref();return M[:len(c),:]
def main():
 H=exact()
 Flag=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 W0=json.loads(Path('FMM-A1678-six-cover-grassmann-intersection.json').read_text())
 R=[]
 for J,U in zip(Flag,W0):
   h=J['axis'];ax=[h,(h+1)%3,(h+2)%3];A=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
   N=sum((a*m for a,m in zip(J['source']['reference'],A)),sp.zeros(9));B=sp.Matrix(J['flags_basis']).applyfunc(sp.Rational)
   Z=[B.inv()*M*N.inv()*B for M in A];P0=set(map(tuple,J['support_offdiag']))
   poly_q=sp.Matrix([u[0]for u in U['plucker_cols']]).applyfunc(sp.Rational)
   Q=sp.zeros(8)
   for (i,j),q in zip(it.combinations(range(8),2),poly_q):Q[i,j]=q;Q[j,i]=-q
   assert Q.rank()==2
   unique=canon(Q)
   group=[]
   for k in range(9):
      rays=[sp.Matrix([[a[i,i]for a in Z]])for i in range(9)];u=rays[k]
      proj=sp.Matrix.hstack(*u.nullspace())
      P={(i,j)for i,j in P0 if i!=k and j!=k}
      C=[(i,j)for i,j in P if not any((i,l)in P and (l,j)in P for l in range(9))]
      G=[]
      for i,j in C:
          V=canon(sp.Matrix.vstack(rays[i],rays[j],sp.Matrix([[W[i,j]for W in Z]]))*proj)
          G.append(V)
      triples=[]
      for I in it.combinations(range(len(C)),3):
         rr,cc=zip(*(C[i]for i in I))
         if len(set(rr))!=3 or len(set(cc))!=3:continue
         if sum(all((i,j)in P for i,j in zip(rr,Q0))for Q0 in it.permutations(cc))!=1:continue
         active=frozenset(i for i in I if G[i].rows==3)
         if active:triples.append(active)
      ts=sorted(set(triples),key=lambda t:(len(t),tuple(t)))
      ctr=[]
      for s0 in ts:
        if not any(v<=s0 for v in ctr):ctr.append(s0)
      E=[sp.eye(7)]
      for I in ctr:
         # Zero observed good triple requires intersecting at least one of its good cover planes.
         cand=[]
         for V in E:
            for i in I:
                X=intersect(V,G[i])
                if X.rows:cand.append(canon(X))
         new=[]
         uniq={tuple(X):X for X in cand}
         for X in sorted(uniq.values(),key=lambda X:-X.rows):
            if not any(V.col_join(X).rank()==V.rows for V in new):new.append(X)
         E=new
         if not E:break
      W=[fmt(X)for X in E]
      print(h,k,'covers',len(G),'all',len(ctr),'surviving',dict(co.Counter(X.rows for X in E)),flush=True)
      group.append(dict(char=k,project=fmt(proj),cover_edges=C,projected_cover_spaces=[fmt(X)for X in G],triples=[sorted(t)for t in ctr],exceptional=W))
   R.append(dict(h=h,unique_nochar_plane=fmt(unique),char_cases=group))
 with Path('FMM-A1679-char-ray-second-direction-cover-arrangement.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
