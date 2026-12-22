"""One-sided odd commutator saturation: exact flags and subquotient rank lower bounds."""
import itertools as it,json
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
from fmm_a1336_common_line_substitution import square_slices
from fmm_a1334_independent_spectral_pin_replay import readtensor,comm,reductions
from fmm_a1327_width10_commutator_flag_subquotient import sub,quo
from fmm_a1240_pole_packet_ranks import koszul,commutator

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text());R=[]
 A=H[0]; D=A['shape']; X=readtensor(A['residual'])
 for h in range(3):
    n=D[(h+1)%3]; M=square_slices(X,D,h)
    # fixed small rational normalization, using nonlinear generic reference coefficients.
    W=next(T for seed in range(1,8)if (T:=sum(((1+(seed+i)**2+2**i)*V for i,V in enumerate(M)),sp.zeros(n))).det())
    Y=[A*W.inv()for A in M];C=[comm(A,B)for A,B in it.combinations(Y,2)]
    K=sp.Matrix.vstack(*C).nullspace();L=sp.Matrix.hstack(*C).columnspace()
    assert len(K)==2 and len(L)==7
    Y0=[*Y,*[sum((j**i*A for i,A in enumerate(Y)),sp.zeros(n))for j in range(1,5)]]; z=max(comm(A,B).rank()for A,B in it.combinations(Y0,2));assert z==7
    for direction,U in [('restrict_L',sub(L,Y)),('quotient_K',quo(K,Y))]:
        X0={(i,j,k):A[j,k]for i,A in enumerate(U)for j,k in it.product(range(U[0].rows),repeat=2)if A[j,k]}
        W0,J=reductions(X0);d=list(map(len,J));T={t:Q(v)for t,v in W0.items()}
        r,c=commutator(T,d,30);K0=[]
        for a in range(3):
            for p in (1,2,3,4):
                if p>=d[a]:continue
                q,m=koszul(T,d,a,p);r=max(q,r);K0.append([a,p,q,m])
        print(h,direction,'shape',d,'LB',r,'comm',c,'koszul',K0,flush=True)
        R.append(dict(mode=h,direction=direction,shape=d,lower=r,pivots=J,comm=c,compact=[[t,str(v)]for t,v in T.items()],koszul=K0))
 with Path('FMM-A1377-odd-saturation-subquotient-bounds-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
