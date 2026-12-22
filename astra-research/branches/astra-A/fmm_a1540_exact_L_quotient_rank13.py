"""Exact rank-13 proof for the three L-quotient cores by incompatible completion flags."""
import itertools as it,json
from pathlib import Path
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def main():
    H=json.loads(Path('FMM-A1539-C-L-commutator-extension-flags-result.json').read_text())
    T=exact();T.pop((9,9,9));R=[]
    for O in H:
        h=O['axis'];a,b=(h+1)%3,(h+2)%3
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(8)]
        Q=next(q for q in O['checks']if q['dims']==[11,11])
        def mm(f):return sum((x*W for x,W in zip(f,M)),sp.zeros(9))
        N=mm(Q['reference']);Z=[W*N.inv()for W in M];X,Y=[mm(Q[f])*N.inv()for f in ('x','y')]
        W=sum((7**i*A for i,A in enumerate(Z)),sp.zeros(9))
        V=W.eigenvects();assert len(V)==9 and all(len(v[2])==1 and v[0].is_Rational for v in V)
        G=sp.Matrix.hstack(*(v[2][0]for v in V));G0=G.inv();assert G*G0==sp.eye(9)
        Z=[G0*A*G for A in Z];X,Y=G0*X*G,G0*Y*G
        # The structural support includes its diagonal and is closed under multiplication/adjugate.
        P={(i,j)for i,j in it.product(range(9),repeat=2)if i==j or any(A[i,j]for A in Z)}
        assert all((i,k)in P for i,j in P for j0,k in P if j==j0)
        assert not any((j,i)in P for i,j in P if i!=j)
        P0=P-{(i,i)for i in range(9)};rows=sorted({i for i,j in P0});cols=sorted({j for i,j in P0})
        assert len(rows)==len(cols)==6
        C=(X*Y-Y*X).extract(rows,cols);D=C.inv()
        K=[]
        for j in cols:
            B=sorted(i for i,j0 in P0 if j0==j)
            if len(B)==1:K.append((B[0],j))
        F=[]
        for i,j in K:
            v=sp.eye(6)[:,rows.index(i)]; F0=[];yes=True
            assert C[:,cols.index(j)]==v*C[rows.index(i),cols.index(j)]
            for A0 in (X,Y):
                A=[(A0*B-B*A0).extract(rows,cols)*D for B in Z]
                W=sum((7**i*V for i,V in enumerate(A)),sp.zeros(6));r=(W*v)[rows.index(i)]
                assert W*v==r*v
                pol=W.charpoly().as_poly().as_expr();x=W.charpoly().gen
                d=sp.diff(pol,x).subs(x,r)
                if not d:yes=False;break
                B=sp.zeros(6)
                # Synthetic division characteristic polynomial by (x-r), evaluate on W.
                p=sp.div(pol,x-r,x)[0]
                for z in sp.Poly(p,x).all_coeffs():B=B*W+z*sp.eye(6)
                B/=d
                assert B*v==v and B.rank()==1 and B*B==B
                s=B[rows.index(i),:]
                # Words of length 0,1 suffice at the saved samples.
                O0=sp.Matrix.vstack(s,*(s*U for U in A))
                z=int(O0.rank())
                F0.append(dict(rho=str(r),rho_simple=str(d),projector_row=list(map(str,s)),r=z))
                if z<4:yes=False;break
            F.append(dict(guard=h,image_row=i,domain_col=j,valid=yes,checks=F0))
        good=[A for A in F if A['valid']]
        assert good,(h,F)
        rec=dict(axis=h,source=Q,original_det=str(N.det()),flags_basis=[[str(x)for x in r]for r in G.tolist()],
                 support_offdiag=sorted(P0),rows=rows,cols=cols,minor=str(C.det()),mandatory_lines=good)
        R.append(rec)
        print(h,'mandatory lines',[(A['image_row'],A['domain_col'],[B['r']for B in A['checks']])for A in good],flush=True)
    with Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
