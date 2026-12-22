"""Find an intrinsic common line of the two saturated six-dimensional extension families."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def main():
    H=exact();H.pop((9,9,9));R=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;n=8
        M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
        rng=random.Random(73689+h);out=None
        for tr in range(25):
            f,u,v=[[rng.randint(-2,2)for _ in range(9)]for _ in range(3)]
            def mat(a):return sum((x*W for x,W in zip(a,M)),sp.zeros(n))
            N=mat(f)
            if not N.det():continue
            R0=N.inv();Y=[W*R0 for W in M];X,Z=mat(u)*R0,mat(v)*R0
            C=X*Z-Z*X
            if C.rank()!=6:continue
            cols=C.rref()[1];rows=C[:,list(cols)].T.rref()[1];C0=C.extract(rows,cols).inv();E=[]
            for A in (X,Z):
                G=[(A*V-V*A).extract(rows,cols)*C0 for V in Y]
                Q=sum((7**i*A for i,A in enumerate(G)),sp.zeros(6));ev=Q.eigenvects()
                if len(ev)!=6 or any(not v[0].is_Rational for v in ev):break
                B=sp.Matrix.hstack(*(v[2][0]for v in ev));D=B.inv();G0=[D*U*B for U in G]
                I0=[z for z in it.combinations(range(6),3)if not any(B0[i,j]for B0 in G0 for j in z for i in range(6)if i not in z)]
                if not I0:continue
                h0=set(I0[0]).intersection(*I0[1:]);E.append([B[:,i]for i in h0])
            if len(E)!=2:continue
            Cs=[A*B-B*A for A,B in it.combinations(Y,2)]
            for A0,B0 in it.product(*E):
                if A0.row_join(B0).rank()>1:continue
                im=C[:,list(cols)]*C0*A0
                A=sp.Matrix.hstack(*im.T.nullspace()).T
                domain=sp.Matrix.hstack(*sp.Matrix.vstack(*(A*D0 for D0 in Cs)).nullspace())
                stable=(domain.cols==3 and all(domain.row_join(U*domain).rank()==3 and im.row_join(U*im).rank()==1 for U in Y)
                        and domain.row_join(im).rank()==3)
                print(h,tr,'line',list(im),'domain',domain.cols,'stable',stable,flush=True)
                if stable:
                    out=dict(h=h,ref=f,u=u,v=v,rows=rows,cols=cols,line=list(map(str,im)),domain=[[str(v)for v in row]for row in domain.tolist()])
                    break
            if out is not None:break
        R.append(dict(h=h,certificate=out))
    with Path('FMM-A1562-double-quotients-intrinsic-common-flag-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
