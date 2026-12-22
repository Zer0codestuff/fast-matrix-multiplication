"""Classify the single-offset pencil under the rank-seven commutation identities."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1386_central_cycle_box_cover_all_marginals_full import setup
from fmm_a1334_independent_spectral_pin_replay import readtensor
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
 V,D=setup();x=sp.symbols('x:3');y=sp.symbols('y:3');R=[]
 for k,A in enumerate(E):
    h=next(h for h in range(3)if h not in A);b,c=(h+1)%3,(h+2)%3
    Q0=[B for i,B in enumerate(E)if h not in B and i!=k];assert len(Q0)==1;B=Q0[0]
    Z=B[b]*B[c].T
    W=project(T,h,V[h]);M=[sp.Matrix(9,9,lambda i,j:W.get(tuple({h:a,b:i,c:j}[v]for v in range(3)),0))for a in range(3)]
    W0=sp.Matrix.hstack(*M,Z).columnspace();W1=sp.Matrix.vstack(*M,Z).rowspace()
    assert len(W0)==len(W1)==7
    I=list(sp.Matrix.hstack(*W0).T.rref()[1]);J0=list(sp.Matrix.vstack(*W1).rref()[1])
    M=[A.extract(I,J0)for A in M];Z=Z.extract(I,J0);N=[A-z*Z for A,z in zip(M,y)]
    P=set()
    for v in [(1,1,1),(1,2,3),(2,1,-1),(0,1,2),(1,0,1),(1,1,0),(1,0,0),(0,1,0),(0,0,1)]:
        Q=sum((a*B for a,B in zip(v,M)),sp.zeros(7))
        A0=Q.adjugate();A1=(Q-Z).adjugate()-A0
        U=A0+sum(v[i]*y[i]for i in range(3))*A1
        for i,j in it.combinations(range(3),2):
            B=N[i]*U*N[j]-N[j]*U*N[i]
            for z in B:
                z=sp.expand(z)
                if z:P.add(sp.Poly(z,*y).monic().as_expr())
    G=sp.groebner(sorted(P,key=str),*y,domain=sp.QQ,order='grevlex')
    A0=sum((u*A for u,A in zip(x,N)),sp.zeros(7));d=sp.factor(A0.det())
    print(k,'ideal',G.exprs,'det',d,flush=True)
    R.append(dict(absent=k,h=h,polys=list(map(str,sorted(P,key=str))),ideal=list(map(str,G.exprs)),det=str(d)))
 with Path('FMM-A1402-missing-five-edge-commutation-and-factor-checks-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
