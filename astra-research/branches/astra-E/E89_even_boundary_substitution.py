"""Common projections removing all 12 one-special corrections in even boundary."""
import json,sys
from itertools import product,combinations
from pathlib import Path
from flint import nmod_mat
from sympy import Matrix
from fractions import Fraction as F
import numpy as np
from E68_even_full_boundary_packets import read,reduce
from koszul_collision_packet_bounds import koszul,P
from math import comb
p=Path(__file__).parent
def run(N,j,tail_only=False):
    T,_r,V=reduce(read(N)['boundary',j]);n=len(V)
    # First 12 terms: exactly four cyclic one-special orbits.
    T=[tuple(Matrix(q)for q in X)for X in T]
    special=Matrix.hstack(*(T[i][0]for i in range(0,12,3)))
    H=Matrix.hstack(*(v for X in T[12:] for v in X),*(v for i in range(0,12,3)for v in T[i][1:]))
    G=Matrix.hstack(*H.columnspace())
    assert G.cols==n-4 and Matrix.hstack(G,special).det()
    make=Matrix.hstack(G,special).inv()[:n-4,:]
    U=[[make*V for V in X] for X in T]
    assert Matrix([[u*v for u in U[i][1] for v in U[i][2]] for i in range(0,12,3)]).rank()==4
    for i in range(0,12,3):
        assert U[i][0]==Matrix.zeros(n-4,1)
        assert all(Matrix.hstack(a,b).rank()==1 for k in (1,2)
                   for a,b in zip(T[i+k],T[i][k:]+T[i][:k],strict=True))
    def mod(x):
        return int(x.p)*pow(int(x.q),-1,P)%P
    rg=np.random.default_rng(599119)
    ans=[]
    for sw in product((1,2),repeat=4):
       W=Matrix.hstack(*(U[j][i]for j,i in zip(range(0,12,3),sw,strict=True)))
       D=Matrix.hstack(*W.T.nullspace()).T;z=D.rows
       assert D*W==Matrix.zeros(z,W.cols)
       A=[[D*v for v in X]for X in U[12:]]
       Z=np.zeros((z,z,z),dtype=np.int64)
       for X in A:
          r0=[[mod(v)for v in V]for V in X]
          Z=(Z+np.multiply.outer(np.multiply.outer(r0[0],r0[1])%P,r0[2])%P)%P
       ar=max(nmod_mat(np.moveaxis(Z,j,0).reshape(z,z*z).tolist(),P).rank()for j in range(3));out=[]
       for k in range(3,z+1,2):
          for j in range(1):
             L=rg.integers(0,P,(k,z),dtype=np.int64);Y=(L@Z.reshape(z,z*z)%P).reshape(k,z,z)
             M=koszul(Y,(k-1)//2);rank=nmod_mat(M.tolist(),P).rank();den=comb(k-1,(k-1)//2);ar=max(ar,(rank+den-1)//den);out.append((rank,den))
       J=dict(endpoint=sw,z=z,projected_lower=ar,rank_lower=12+ar,projected_active=sum(all(any(V)for V in X)for X in A),koszul=out)
       print(J,flush=True);ans.append(J)
    (p/f'E89-EVEN-BOUNDARY-SUBSTITUTION-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
