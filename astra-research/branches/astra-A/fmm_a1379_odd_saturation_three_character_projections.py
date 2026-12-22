"""Projected rank bounds after eliminating forced character sets in the odd saturation case."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1336_common_line_substitution import square_slices,eigenlines
from fmm_a1334_independent_spectral_pin_replay import readtensor,comm,reductions
from fmm_a1240_pole_packet_ranks import koszul,commutator

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];D=H['shape'];X=readtensor(H['residual']);R=[]
 for h in range(3):
    n=D[(h+1)%3];M=square_slices(X,D,h)
    W=next(T for seed in range(1,8)if (T:=sum(((1+(seed+i)**2+2**i)*V for i,V in enumerate(M)),sp.zeros(n))).det())
    Y=[A*W.inv()for A in M];C=[comm(A,B)for A,B in it.combinations(Y,2)]
    K=sp.Matrix.vstack(*C).nullspace();L=sp.Matrix.hstack(*C).T.nullspace()
    l=list(eigenlines(K,Y));r=list(eigenlines(L,[A.T for A in Y]));assert len(l)==len(r)==2
    for name,I in [(f'left+{i}',l+[r[i]])for i in range(2)]+[(f'right+{i}',r+[l[i]])for i in range(2)]:
        Q0=sp.Matrix(I);U=Q0.nullspace()
        Z=[sum((z*A for z,A in zip(u,M)),sp.zeros(n))for u in U]
        X0={(i,j,k):A[j,k]for i,A in enumerate(Z)for j,k in it.product(range(n),repeat=2)if A[j,k]}
        W0,J=reductions(X0);d=list(map(len,J));T={t:Q(v)for t,v in W0.items()}
        a,b=commutator(T,d,30);K0=[]
        for i in range(3):
            for p in (1,2,3,4):
                if p>=d[i]:continue
                q,m=koszul(T,d,i,p);a=max(q,a);K0.append([i,p,q,m])
        print(h,name,d,'LB',a,'rank requirements',b,flush=True)
        R.append(dict(mode=h,name=name,projection=[list(map(str,u))for u in U],shape=d,lower=a,comm=b,koszul=K0))
 with Path('FMM-A1379-odd-saturation-three-character-projections-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
