"""Use F687's verified 3+3 test on the double-L quotients."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def main():
    H=exact();H.pop((9,9,9));R=[];a0,b0,c0=sp.symbols('p q r')
    for J0 in [*it.combinations(range(3),2),(0,1,2)]:
        h=next((x for x in range(3)if x not in J0),0);a,b=(h+1)%3,(h+2)%3;n=8;t=2*(3 if len(J0)==2 else 2);d=9-int(h in J0)
        M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(d)]
        Q=[[[int(V[i,j])%P for j in range(n)]for i in range(n)]for V in M]
        def mat(f,mod=False):
            if mod:return [[sum(x*V[i][j]for x,V in zip(f,Q))%P for j in range(n)]for i in range(n)]
            return sum((x*V for x,V in zip(f,M)),sp.zeros(n))
        rr=random.Random(74101+19*h+len(J0));data=None;tested=0;hist={}
        for tr in range(50):
            f,u,v,w=[[rr.randint(-2,2)for _ in range(d)]for _ in range(4)]
            U=mat_inv(mat(f,True))
            if U is None:continue
            X,Y=mm(mat(u,True),U),mm(mat(v,True),U);A,B=mm(X,Y),mm(Y,X)
            r=rank_dense([[(a-b)%P for a,b in zip(x,y)]for x,y in zip(A,B)])
            if r<t:continue
            N=mat(f);N0=N.inv();X,Y,Z=[mat(x)*N0 for x in (u,v,w)]
            C=X*Y-Y*X;D=Y*Z-Z*Y;E=Z*X-X*Z
            col=C.rref()[1];rows=C[:,list(col)].T.rref()[1]
            if len(col)<t:continue
            for i,j in it.product(it.combinations(rows,t),it.combinations(col,t)):
                F=a0*C.extract(i,j)+b0*D.extract(i,j)+c0*E.extract(i,j)
                f0=sp.Poly(F.det(method='domain-ge'),a0,b0,c0,domain=sp.QQ)
                if not f0:continue
                fs=sp.factor_list(f0.monic().as_expr(),a0,b0,c0)[1]
                deg=tuple(sorted(sp.Poly(x,a0,b0,c0).total_degree()for x,z in fs for _ in range(z)))
                k=len(deg);ds={sum(deg[i]for i in J)for r0 in range(k+1)for J in it.combinations(range(k),r0)}
                tested+=1;hist[str(deg)]=hist.get(str(deg),0)+1
                # A nondegenerate quadratic or an explicit absolute irreducibility check
                # is needed before promoting a missing split over Q to a geometric one.
                if t//2 not in ds:
                    data=dict(ref=f,u=u,v=v,w=w,minor_rows=i,minor_cols=j,det=str(N.det()),factors=[[str(x),e]for x,e in fs],degrees=deg)
                    break
            if data is not None or tested>=8:break
        row=dict(quotients=J0,h=h,tested=tested,degree_hist=hist,candidate=data)
        R.append(row);print(row,flush=True)
    with Path('FMM-A1554-quotient-ladder-balanced-minor-candidates.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
