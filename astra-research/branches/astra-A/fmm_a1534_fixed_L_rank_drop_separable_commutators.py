"""Global fixed-L rank-drop constraints: a rank-seven commutator plus a two-column update."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def main():
    T=exact();T.pop((9,9,9));R=[];U0=sp.symbols('u:9');V0=sp.symbols('v:9')
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if g==h else i if g==a else j)for g in range(3)),0))for k in range(9)]
        Mp=[[[int(V[i,j])%P for j in range(9)]for i in range(9)] for V in M]
        def mat(f,mod=False):
            if mod:return [[sum(x*V[i][j]for x,V in zip(f,Mp))%P for j in range(9)]for i in range(9)]
            return sum((x*V for x,V in zip(f,M)),sp.zeros(9))
        rr=random.Random(2362789+h);seen=set()
        for k in range(300):
            w,u,v=[[rr.randint(-2,2)for _ in range(9)]for j in range(3)];w[8]=v[8]=0;u[8]=1
            q=mat_inv(mat(w,True))
            if q is None:continue
            X,Y=mm(mat(u,True),q),mm(mat(v,True),q)
            F,G=mm(X,Y),mm(Y,X);r=rank_dense([[(f-g)%P for f,g in zip(e,z)]for e,z in zip(F,G)])
            if r!=7:continue
            N=mat(w);N0=N.inv();X=mat(u)*N0;Y=mat(v)*N0;C=X*Y-Y*X
            L=sp.Matrix.hstack(*C.T.nullspace()).T;K=sp.Matrix.hstack(*C.nullspace())
            assert L.rows==K.cols==2
            A=sp.Matrix(U0);B=sp.Matrix([V0])*N0
            d1=sp.Matrix.hstack(L*A,L*Y*A).det();d2=(B*Y*K).col_join(B*K).det()
            S=[]
            for d,z in ((d1,U0),(d2,V0)):
                f=sp.Poly(d,*z,domain=sp.QQ)
                if not f:break
                S.append(sp.factor(f.monic().as_expr()))
            if len(S)!=2:continue
            sig=tuple(map(str,S))
            if sig in seen:continue
            seen.add(sig);R.append(dict(axis=h,row_axis=a,col_axis=b,w=w,u=u,v=v,det=str(N.det()),factors=sig))
            if len(seen)>=30:break
        print(h,'constraints',len(seen),flush=True)
    with Path('FMM-A1534-fixed-L-separable-commutator-constraints-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
