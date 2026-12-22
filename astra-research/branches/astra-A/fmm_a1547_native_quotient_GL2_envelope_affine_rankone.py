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
    from fmm_a1464_completion_packet_barrier_and_jacobian import packets
    from fmm_a1237_portal_native_shears import ray
    G0,_=packets(R);L=[11,9,10];K=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        def dyad(i,j):
            return sp.Matrix([sp.Rational(R[i][a].get(p,0))for p in P[a]])*sp.Matrix([sp.Rational(R[j][b].get(p,0))for p in P[b]]).T
        M=[dyad(i,i)for i in range(len(R))]+[dyad(i,j)for g in G0 if len(g)==2 and len({ray(R[i][h])for i in g})==1 for i,j in it.permutations(g,2)]
        assert sp.Matrix.hstack(*(sp.Matrix(list(V))for V in M)).rank()==len(M)
        X=sp.symbols(f'x:{len(M)-1}')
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
    with Path('FMM-A1547-native-quotient-GL2-envelope-affine-rankone-result.json').open('x')as file:json.dump(K,file,indent=2)
if __name__=='__main__':main()
