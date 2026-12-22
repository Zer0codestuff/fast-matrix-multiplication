"""Look for exact multi-L quotient ranks using saturated diagonal-extension flags."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def main():
    H=exact();H.pop((9,9,9));R=[]
    for J0 in [*it.combinations(range(3),2),(0,1,2)]:
        h=next((x for x in range(3)if x not in J0),0);a,b=(h+1)%3,(h+2)%3;n=8;t=2*(3 if len(J0)==2 else 2);d=9-int(h in J0)
        M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(d)]
        Q=[[[int(V[i,j])%P for j in range(n)]for i in range(n)]for V in M]
        def mat(f,mod=False):
            if mod:return [[sum(x*V[i][j]for x,V in zip(f,Q))%P for j in range(n)]for i in range(n)]
            return sum((x*V for x,V in zip(f,M)),sp.zeros(n))
        rr=random.Random(784539+19*h+len(J0));data=None;best=0
        for tr in range(150):
            f,u,v=[[rr.randint(-2,2)for _ in range(d)]for _ in range(3)]
            U=mat_inv(mat(f,True))
            if U is None:continue
            X,Y=mm(mat(u,True),U),mm(mat(v,True),U);A,B=mm(X,Y),mm(Y,X)
            r=rank_dense([[(a-b)%P for a,b in zip(x,y)]for x,y in zip(A,B)])
            best=max(r,best)
            if r<t:continue
            N=mat(f);N0=N.inv();Z=[A*N0 for A in M];X,Y=mat(u)*N0,mat(v)*N0
            W=sum((5**i*A for i,A in enumerate(Z)),sp.zeros(n));V=W.eigenvects()
            if len(V)!=n or any(not v[0].is_Rational for v in V):continue
            B=sp.Matrix.hstack(*(v[2][0]for v in V));B0=B.inv();Z=[B0*A*B for A in Z];X,Y=B0*X*B,B0*Y*B
            D={(i,j)for i,j in it.product(range(n),repeat=2)if i!=j and any(A[i,j]for A in Z)}
            if any((i,k)not in D for i,j in D for j0,k in D if j==j0):continue
            rows=sorted({i for i,j in D});cols=sorted({j for i,j in D})
            if len(rows)!=t or len(cols)!=t:continue
            C=(X*Y-Y*X).extract(rows,cols)
            if not C.det():continue
            C0=C.inv();found=[]
            for j in cols:
                K=[i for i,k in D if k==j]
                if len(K)!=1:continue
                i=K[0];G=sp.eye(t)[:,rows.index(i)];F=[]
                for A0 in (X,Y):
                    R0=[(A0*B1-B1*A0).extract(rows,cols)*C0 for B1 in Z]
                    A=sum((5**i*W for i,W in enumerate(R0)),sp.zeros(t));rho=(A*G)[rows.index(i)]
                    assert A*G==rho*G
                    L0=(A-rho*sp.eye(t)).T.nullspace()
                    if len(L0)!=1 or not L0[0].dot(G):break
                    w=L0[0].T/L0[0].dot(G);d0=sp.Matrix.vstack(w,*(w*V for V in R0)).rank()
                    if d0<t//2+1:break
                    F.append(dict(r=d0,character=str(rho)))
                if len(F)==2:found.append(dict(line=i,column=j,profiles=F))
            if found:
                data=dict(ref=f,u=u,v=v,det=str(N.det()),support=sorted(D),rows=rows,cols=cols,minor=str(C.det()),mandatory=found,basis=[[str(z)for z in u]for u in B.tolist()])
                break
        R.append(dict(quotients=J0,h=h,d=d,threshold=t,max=best,certificate=data))
        print(J0,h,'max',best,'cert',bool(data),flush=True)
    with Path('FMM-A1544-multi-L-quotient-ladder-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
