"""14-product boundary quotient after simultaneous nuisance substitution."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations,permutations
from collections import defaultdict
from sympy import Matrix
from flint import nmod_mat
from math import comb
import json,time,sys
import numpy as np
from koszul_collision_packet_bounds import koszul,P
from E63_E36_residual_cyclic_obstruction import B
p=Path(__file__).resolve().parent
def run():
 J=json.load(open(p/'E68-even-boundary-and-center-packets-n34.json'))
 J=next(q for q in J if (q['kind'],q['i'])==('boundary',2))
 T=[[tuple(F(x)for x in V)for V in W]for W in J['fac']];n=J['span']
 I={j*3+k for j in range(4)for k in range(3)}
 # Manual boundary recipe places nuisance on first factor (before cyclic rotation).
 special=[T[j*3][0]for j in range(4)]
 D=Matrix([V for j,W in enumerate(T)for k,V in enumerate(W)if not(j in I and (j+k)%3==0)]).transpose().columnspace()
 print('ambient',n,'core',len(D),'special',len(special),flush=True)
 M=Matrix.hstack(*D,*(Matrix(q)for q in special));assert M.shape==(n,n)and M.det()
 L=M.inv();U=[[L*Matrix(V)for V in W]for W in T]
 for j,t in enumerate(U):
    assert [(k,[i for i in range(len(D),n)if V[i]])for k,V in enumerate(t)if any(V[i]for i in range(len(D),n))]==([(0 if j%3==0 else 3-j%3,[len(D)+j//3])]if j in I else [])
 C=[tuple(V[:len(D)]for V in W)for j,W in enumerate(U)if j not in I]
 N=[tuple(U[j*3][k][:len(D)]for k in(1,2))for j in range(4)]
 R=[]
 for e in product((0,1),repeat=4):
    f=Matrix([V[i]for V,i in zip(N,e,strict=True)]);U0=Matrix.hstack(*f.nullspace()).transpose();d0=U0.rows
    D0=[tuple(U0*Matrix(q)for q in W)for W in C];R0=Matrix([list(a)for W in D0 for a in W]);n0=R0.rank();_,ids=R0.rref()
    # use independent physical coefficient coordinates; restriction is an isomorphism of the factor support.
    W0=[tuple(tuple(a[i]for i in ids)for a in W)for W in D0]
    dd=lambda a:int(a.p)*pow(int(a.q),-1,P)%P
    T0=np.zeros((n0,)*3,dtype=np.int64)
    for W in W0:
       u,v,w=(np.array([dd(x)for x in a],dtype=np.int64)for a in W);T0=(T0+(np.multiply.outer(np.multiply.outer(u,v)%P,w)%P))%P
    ans=[]
    for k in (3,5,7,9):
       if k>n0:continue
       r=(k-1)//2;q=comb(k-1,r);L0=np.random.default_rng(42).integers(0,P,(k,n0),dtype=np.int64)
       M0=(L0@T0.reshape(n0,-1)%P).reshape(k,n0,n0);X=koszul(M0,r);k0=nmod_mat(X.tolist(),P).rank();ans.append([k,k0,q,(k0+q-1)//q])
    b_rank=None
    if n0==7:
        TQ=defaultdict(int)
        for t in W0:
          for i,j,k in product(range(7),repeat=3):
             if t[0][i] and t[1][j]and t[2][k]:TQ[i,j,k]+=t[0][i]*t[1][j]*t[2][k]
        alt={I:sum((-1)**sum(K[i]>K[j]for i,j in combinations(range(3),2))*TQ[K]for K in permutations(I))for I in combinations(range(7),3)}
        b_rank=Matrix(B(alt)).rank()
    Q=dict(quotient_bits=e,unprojected_core=len(D),quotient_dim=d0,span=n0,terms=sum(all(any(V)for V in W)for W in W0),koszul=ans,G2rank=b_rank,coeffs=[[[str(x)for x in V]for V in W]for W in W0]);R.append(Q);print({k:v for k,v in Q.items()if k!='coeffs'},flush=True)
 (p/'E70-even-boundary-residual-quotients.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run()
