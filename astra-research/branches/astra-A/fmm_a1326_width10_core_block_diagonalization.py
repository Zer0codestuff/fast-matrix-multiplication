"""Find the exact invariant 4+3 block decomposition of the width-ten core."""
import itertools as it,json
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']};R=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M=[sp.zeros(7)for _ in range(7)]
      for t,c in X.items():M[t[h]][t[a],t[b]]=sp.Rational(c)
      V=None
      for z in range(1,10):
        T=sum((z**i*A for i,A in enumerate(M)),sp.zeros(7))
        if T.det():V=T;break
      assert V is not None
      Y=[A*V.inv()for A in M]
      C=[A*B-B*A for A,B in it.combinations(Y,2)]
      U=sp.Matrix.hstack(*C).columnspace();W=sp.Matrix.vstack(*C).nullspace()
      G=sp.Matrix.hstack(*U,*W);assert G.shape==(7,7)and G.det()
      Z=[G.inv()*A*G for A in Y]
      assert all(N[:4,4:]==sp.zeros(4,3)and N[4:,:4]==sp.zeros(3,4)for N in Z)
      blocks=[]
      for d,start in ((4,0),(3,4)):
        Q0={(i,j,k):Q(A[start+j,start+k])for i,A in enumerate(Z)for j,k in it.product(range(d),repeat=2)if A[start+j,start+k]}
        Q1,D=compact(Q0);r,l=commutator(Q1,D,7);B=[]
        for u in range(3):
            for p in (1,2,3):
                if p>=D[u]:continue
                q,m=koszul(Q1,D,u,p);B.append([u,p,q,m]);r=max(r,q)
        mm=sp.Matrix([ [Z[i][start+j,start+k]for j,k in it.product(range(d),repeat=2)]for i in range(7)])
        print(h,d,'shape',D,'ranklower',r,'basis slices',mm.rref()[1], 'comm',l,'Koszul',B,flush=True)
        blocks.append(dict(d=d,shape=D,block=[[list(t),str(v)]for t,v in Q0.items()],compact=[[list(t),str(v)]for t,v in Q1.items()],
                            rank_lower=r,Koszul=B))
      R.append(dict(mode=h,reference=[z**i for i in range(7)],G=[[str(v)for v in A]for A in G.tolist()],blocks=blocks))
    with Path('FMM-A1326-width10-core-block-diagonalization-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
