"""Global cubic equations for A1463 with external components of w allowed."""
import itertools as it,json
from pathlib import Path
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1526_completion_global_cubic_torus import inp,pureK,wedge

def main():
    T=exact();P=sp.symbols('w:27');W=[sp.Matrix([*P[9*h:9*h+9],0])for h in range(3)]
    sources=sp.eye(10);L=sources[:,8];s=sources[:,9];D=[]
    J=json.loads(Path('FMM-A1524-completion-commutator-tangent-equations-result.json').read_text())
    for z,R in enumerate(J):
        h=R['axis'];a,b=(h+1)%3,(h+2)%3
        F0=sp.Matrix([R[v]for v in ('ref','u','v')])
        U=sp.Matrix.hstack(F0*s,F0*L)
        if U.rank()!=2:continue
        X=next(X for X in (U.row_join(v)for v in sp.eye(3).columnspace())if X.det())
        F=X.inv()*F0
        assert F*s==sp.eye(3)[:,0] and F*L==sp.eye(3)[:,1]
        M=[sp.zeros(10)for _ in range(3)]
        for t,v in T.items():
            for i,f in enumerate(F[:,t[h]]):
                if f:M[i][t[a],t[b]]+=v*f
        A=inp(M);assert A.rank()==27
        # A basis coordinate x1⊗s_B* is removed from the domain
        # and (e0∧e1)⊗s_C is quotiented in the codomain.
        rows=[i for i in range(30)if i!=9];cols=[i for i in range(30)if i!=19]
        assert A[:,19]==sp.eye(30)[:,9]
        B=A.extract(rows,cols);assert B.rank()==26
        E=sp.Matrix.hstack(*B.T.nullspace()).T;G=sp.Matrix.hstack(*B.nullspace())
        C=[pureK(F*W[h],s,L),pureK(F*L,W[a],s),pureK(F*s,L,W[b])]
        ext=[pureK(F*s,s,L),pureK(F*L,s,s),pureK(F*s,L,s)]
        H=[V.extract(rows,cols)for V in C];Z=[V.extract(rows,cols)for V in ext]
        HZ=[x+y for x,y in zip(H,Z)]
        assert all(not any(HZ[0][:,j])for j,i in enumerate(cols)if i!=29)
        assert all(not any(Z[1][:,j])for j,i in enumerate(cols)if i!=29)
        # Entire family 1 contributes to one row, row index 29 (original).
        assert all(not any(HZ[1][i,:])for i,j in enumerate(rows)if j!=29)
        # Family 2 contributes to a known wedge transform times one rank-one left/right pair.
        assert HZ[2].rank()<=2
        V=[(E*X*G).applyfunc(sp.expand)for X in H]
        t=sp.symbols('a:3')
        pol=sp.Poly(sum((x*B for x,B in zip(t,V)),sp.zeros(3)).det(),*t)
        if pol.coeff_monomial(t[0]*t[1]*t[2]):
            f=sp.Poly(pol.coeff_monomial(t[0]*t[1]*t[2]),*P,domain=sp.QQ).monic().as_expr()
            D.append(dict(record=z,axis=h,projection=[[str(v)for v in x]for x in F.tolist()],cubic=str(sp.factor(f)),base_r=26,ext_collision_all_killed=True))
        print(z,'nonzero',len(D),flush=True)
    Q0=[P[2]-P[3],P[12]-P[13],P[18]+P[19]];r=[]
    for h in range(3):
        F=[]
        for d in D:
            f=sp.cancel(sp.sympify(d['cubic'])/sp.prod(Q0[g]for g in range(3)if g!=h))
            X=P[9*h:9*h+9]
            if f.free_symbols and f.free_symbols<=set(X) and sp.Poly(f,*X).total_degree()==1:F.append(f)
        M=sp.Matrix([[v.coeff(x)for x in P[9*h:9*h+9]]for v in F]);r.append(dict(axis=h,r=M.rank(),equations=list(map(str,F))))
    with Path('FMM-A1528-exterior-allowed-neutral-torus-result.json').open('x')as file:json.dump(dict(equations=D,conditional_ranks=r),file,indent=2)
    print(r)
if __name__=='__main__':main()
