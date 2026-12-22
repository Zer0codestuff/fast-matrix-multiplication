"""Balanced projections killing unchanged first-polar pins in the completion."""
import itertools as it,json
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1451_high_degree_exact_koszul import k2

def main():
    T=exact();T.pop((9,9,9));x=sp.symbols('x:9');S=sp.eye(9)
    L=[x[2]-x[3],x[3]-x[4],x[0]+x[1]];P=[]
    for h,f in enumerate(L):
        a,b=(h+1)%3,(h+2)%3
        M=sp.Matrix(9,9,lambda i,j:sum(f.coeff(x[k])*T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0)for k in range(9)))
        assert M.rank()==1
        P.append({a:M.columnspace()[0],b:M.rowspace()[0].T})
    for h in range(3):
        for j in range(3):
            if h!=j:assert not P[j][h].dot(sp.Matrix([L[h].coeff(v)for v in x]))
    R=[]
    for e in it.product(range(3),repeat=3):
        active=[h for h,z in enumerate(e)if z]
        if not active:continue
        dirs=[[]for h in range(3)]
        for h in active:
            g=(h+e[h])%3;dirs[g].append(P[h][g].T)
        H=[sp.Matrix.vstack(*D).nullspace()if D else [S[:,i]for i in range(9)]for D in dirs]
        V=T
        for h,U in enumerate(H):V=project(V,h,U)
        X,d=compact({t:Q(v)for t,v in V.items()});r,c=commutator(X,d,15-len(active))
        K=[]
        for h in range(3):
            n=d[h]
            for p in (max(1,(n-1)//2),):
                k,z=koszul(X,d,h,p);K.append([h,p,k,z]);r=max(r,k)
        F=dict(codes=e,active=active,lb_C=r,shape=d,comm=c,koszul=K,L_survives=[any(B[8]for B in U)for U in H])
        R.append(F);print(F,flush=True)
    with Path('FMM-A1536-first-polar-pin-projection-balance-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
