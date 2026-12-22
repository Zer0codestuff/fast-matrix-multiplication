"""Different references, left eigencovectors instead of spectral-polynomial projectors."""
import itertools as it,json,random
from pathlib import Path
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def main():
    H=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
    T=exact();T.pop((9,9,9));R=[]
    for O in H:
        h=O['axis'];a,b=(h+1)%3,(h+2)%3;i,j=[O['mandatory_lines'][0][k]for k in ('image_row','domain_col')];rows,cols=O['rows'],O['cols']
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(8)]
        B=sp.Matrix([[sp.Rational(x)for x in r]for r in O['flags_basis']]);J=B.inv()
        def mat(f):return sum((z*A for z,A in zip(f,M)),sp.zeros(9))
        N0=mat(O['source']['reference']);D0=N0.inv()
        Y0=[J*(A*D0)*B for A in M]
        S={(i,j)for i,j in it.product(range(9),repeat=2)if any(A[i,j]for A in Y0)and i!=j}
        assert sorted(S)==[tuple(p)for p in O['support_offdiag']]
        assert all((u,w)in S for u,v in S for v0,w in S if v==v0)
        assert sorted(x for x,y in S if y==j)==[i]
        G=sp.eye(6)[:,rows.index(i)];rng=random.Random(243755+h);point=None
        for tr in range(48):
            f,u,v=[[rng.randint(-2,2)for _ in range(8)]for _ in range(3)]
            N=mat(f)
            if not N.det():continue
            R0=N.inv();Y=[J*A*R0*B for A in M];X0,X1=[J*mat(w)*R0*B for w in (u,v)]
            C=(X0*X1-X1*X0).extract(rows,cols)
            if not C.det():continue
            P=C.inv();K=[]
            for U in (X0,X1):
                F=[(U*A-A*U).extract(rows,cols)*P for A in Y]
                assert all(A*G==G*(A*G)[rows.index(i)]for A in F)
                A=sum(((5**i)*V for i,V in enumerate(F)),sp.zeros(6));rho=(A*G)[rows.index(i)]
                W=(A-rho*sp.eye(6)).T.nullspace()
                if len(W)!=1 or not W[0].dot(G):break
                p=W[0].T/W[0].dot(G)
                # Algebraic simplicity follows here from geom=1 and pairing with the
                # corresponding right vector nonzero (no Jordan chain leading to G).
                X=sp.Matrix.vstack(p,*(p*Q for Q in F));r=int(X.rank())
                if r<4:break
                K.append(dict(eigen=str(rho),p=list(map(str,p)),rank=r))
            if len(K)==2:
                point=dict(reference=f,u=u,v=v,det=str(N.det()),minor=str(C.det()),results=K)
                break
        assert point
        R.append(dict(axis=h,certificate=point));print(h,point,flush=True)
    with Path('FMM-A1543-orthogonal-replay-all-L-quotients-rank13-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
