"""Look for factored-pencil obstructions to a rank drop subtracting x L L."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def main():
    H=exact();H.pop((9,9,9));R=[];a0,b0,c0=sp.symbols('p q r');rr=random.Random(74101)
    for hshift in range(3):
      for s0 in range(3):
        x=[rr.randint(-2,2)for _ in range(9)]
        T=H.copy()
        for i,v in enumerate(x):
            p=tuple(i if j==hshift else 8 for j in range(3));T[p]=T.get(p,0)+v
        h=hshift; a,b=(h+1)%3,(h+2)%3;n=9;t=8;d=9
        M=[sp.Matrix(n,n,lambda i,j:T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(d)]
        Q=[[[int(V[i,j])%P for j in range(n)]for i in range(n)]for V in M]
        def mat(f,mod=False):
            if mod:return [[sum(x*V[i][j]for x,V in zip(f,Q))%P for j in range(n)]for i in range(n)]
            return sum((x*V for x,V in zip(f,M)),sp.zeros(n))
        data=None;tested=0;hist={}
        for tr in range(30):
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
                if t//2 not in ds:
                    data=dict(ref=f,u=u,v=v,w=w,minor_rows=i,minor_cols=j,det=str(N.det()),factors=[[str(x),e]for x,e in fs],degrees=deg)
                    break
            if data is not None or tested>=3:break
        row=dict(shift=hshift,v=x,h=h,tested=tested,degree_hist=hist,candidate=data)
        R.append(row);print(row,flush=True)
    with Path('FMM-A1565-L-pair-shift-balanced-minor-pilot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
