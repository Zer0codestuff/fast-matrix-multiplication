"""Global bilinear constraints for inner-only completion via torus and restricted Koszul minors."""
import itertools as it,json,random,collections as co
from pathlib import Path
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def wedge(u):
    return sp.Matrix(3,3,lambda i,j: [u[a] if j==b else -u[b] if j==a else 0 for a,b in [(0,1),(0,2),(1,2)]][i])
def pureK(u,v,w):
    return sp.kronecker_product(wedge(u),w*v.T)
def inp(B):
    K=sp.zeros(30)
    for i,j in enumerate(((0,1),(0,2),(1,2))):
        a,b=j;K[10*i:10*i+10,10*a:10*a+10]=-B[b].T
        K[10*i:10*i+10,10*b:10*b+10]=B[a].T
    return K

def main():
    T=exact()
    P=sp.symbols('w:27');W=[sp.Matrix([*P[9*h:9*h+9],0])for h in range(3)]
    sources=sp.eye(10);L=sources[:,8];s=sources[:,9];D=[]
    J=json.loads(Path('FMM-A1524-completion-commutator-tangent-equations-result.json').read_text())
    for z,R in enumerate(J):
        h=R['axis'];a,b=(h+1)%3,(h+2)%3
        F=sp.Matrix([R[v]for v in ('ref','u','v')])
        M=[sp.zeros(10)for _ in range(3)]
        for t,v in T.items():
            for i,f in enumerate(F[:,t[h]]):
                if f:M[i][t[a],t[b]]+=v*f
        A=inp(M);assert A.rank()==27
        Q=sp.Matrix.hstack(*A.nullspace());D0=sp.Matrix.hstack(*A.T.nullspace()).T
        pert=[pureK(F*W[h],s,L),pureK(F*L,W[a],s),pureK(F*s,L,W[b])]
        # Check orientation independently against contraction-entry assembly.
        for j in range(3):
            u,v,w=[(F*W[h],s,L),(F*L,W[a],s),(F*s,L,W[b])][j]
            assert pert[j]==inp([u[i]*v*w.T for i in range(3)])
        X=sp.Matrix.hstack(*(sp.kronecker_product(v,s)for v in wedge(F*L).columnspace()))
        Y=sp.Matrix.hstack(*(sp.kronecker_product(v,L)for v in wedge(F*s).T.columnspace()))
        assert X.cols==Y.cols==2
        # Delete a direction in the old image, preserving first-order directions.
        # The base drops from 27 to 26; use the leading cubic coefficient instead.
        for side,B0,i in [(0,X,1),(1,Y,2)]:
            W0=(D0*B0 if not side else Q.T*B0).nullspace()
            if len(W0)!=1:continue
            p=B0*W0[0]
            N0=A if not side else A.T
            z0,v=N0.gauss_jordan_solve(p)
            z0=z0.subs(dict.fromkeys(v,0))
            E=D0 if not side else D0.col_join(z0.T)
            G=Q.row_join(z0) if not side else Q
            assert (E.rows,G.cols) in ((3,4),(4,3))
            V0=[(E*C*G).applyfunc(sp.expand) for C in pert]
            x=sp.symbols('x:3')
            Z={}
            for r,c in it.product(it.combinations(range(E.rows),3),it.combinations(range(G.cols),3)):
                M0=sum((x[j]*V0[j].extract(r,c) for j in range(3)),sp.zeros(3))
                pol=sp.Poly(M0.det(),*x)
                for m,f in pol.terms():
                    if f and m[i]==1:
                        g=sp.Poly(f,*P,domain=sp.QQ).monic().as_expr()
                        Z[(m,str(sp.factor(g)))]=1
            if Z:D.append(dict(record=z,axis=h,side=side,protected=i,equations=[dict(power=m,poly=g)for m,g in Z]))
        print('record',z,'eq batches',len(D),flush=True)
    with Path('FMM-A1526-inner-only-global-cubic-necessary-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
