"""Global characteristic-zero rank-one locus in each native rank13-lift affine paired space."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
    T=tensor(R);P=marginal_pivots(T)
    L=[11,9,10];X=sp.symbols('x:13');K=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[sp.Matrix([sp.Rational(v[a].get(p,0))for p in P[a]])*sp.Matrix([sp.Rational(v[b].get(p,0))for p in P[b]]).T for v in R]
        assert sp.Matrix.hstack(*(sp.Matrix(list(V))for V in M)).rank()==14
        U=M[L[h]]+sum((x*V for x,V in zip(X,[V for i,V in enumerate(M)if i!=L[h]])),sp.zeros(9))
        E=[]
        for i,j in it.product(it.combinations(range(9),2),repeat=2):
            V=U.extract(i,j)
            f=sp.Poly(V[0,0]*V[1,1]-V[0,1]*V[1,0],*X,domain=sp.QQ)
            if f:
                p=f.monic().as_expr()
                if p not in E:E.append(p)
        G=sp.groebner(E,*X,domain=sp.QQ,order='grevlex')
        Y=dict(axis=h,missing=L[h],n_equations=len(E),basis=list(map(str,G)),zero_dimensional=G.is_zero_dimensional)
        print(Y,flush=True)
        K.append(Y)
    with Path('FMM-A1545-native-quotient-span-affine-rankone-result.json').open('x')as file:json.dump(K,file,indent=2)
if __name__=='__main__':main()
