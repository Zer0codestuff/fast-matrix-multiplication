"""One common degree-k factor of all top minors at fixed rows/columns, not independent splitting."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def main():
    H=exact();H.pop((9,9,9));R=[];a0,b0,c0=sp.symbols('p q r')
    for J0 in it.combinations(range(3),2):
        h=next(x for x in range(3)if x not in J0);a,b=(h+1)%3,(h+2)%3;n=8;t=6;d=9
        M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(d)]
        Q=[[[int(V[i,j])%P for j in range(n)]for i in range(n)]for V in M]
        def mat(f,mod=False):
            if mod:return [[sum(x*V[i][j]for x,V in zip(f,Q))%P for j in range(n)]for i in range(n)]
            return sum((x*V for x,V in zip(f,M)),sp.zeros(n))
        rr=random.Random(74101+19*h+len(J0));data=None;tested=0;hist={}
        for tr in range(160):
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
            F=a0*C+b0*D+c0*E
            X0=sp.Poly(F.extract(rows,col).det(method='domain-ge'),a0,b0,c0,domain=sp.QQ)
            if not X0:continue
            for side,fixed in ((0,rows),(1,col)):
                g=X0.monic();goods=[]
                for new in it.combinations(range(n),t):
                    i,j=(fixed,new)if side==0 else (new,fixed)
                    U0=F.extract(i,j)
                    if any(not any(U0[:,k])or not any(U0[k,:])for k in range(t)):continue
                    f0=sp.Poly(U0.det(method='domain-ge'),a0,b0,c0,domain=sp.QQ)
                    if not f0:continue
                    f0=f0.monic();new_g=sp.gcd(g,f0).monic()
                    if not goods or new_g!=g:goods.append(dict(r=i,c=j,minor=str(f0.as_expr())))
                    g=new_g
                    if g.total_degree()<3:break
                hist[str(g.total_degree())]=hist.get(str(g.total_degree()),0)+1
                if g.total_degree()<3:
                    data=dict(ref=f,u=u,v=v,w=w,side=side,fixed=fixed,det=str(N.det()),gcd=str(g.as_expr()),degree=g.total_degree(),minors=goods)
                    break
            tested+=1
            if data is not None or tested>=8:break
        row=dict(quotients=J0,h=h,tested=tested,gcd_hist=hist,certificate=data)
        R.append(row);print(row,flush=True)
    with Path('FMM-A1561-double-quotients-joint-balanced-gcd-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
