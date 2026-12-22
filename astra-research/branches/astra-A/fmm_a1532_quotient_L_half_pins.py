"""Look for spectral pins at the attained six-commutator bound of C/L."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def main():
    T=exact();T.pop((9,9,9));R=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if g==h else i if g==a else j)for g in range(3)),0))for k in range(8)]
        F=next(B for j in range(1,8)if (B:=sum((j**i*A for i,A in enumerate(M)),sp.zeros(9))).det())
        Y=[A*F.inv()for A in M];V=[A*B-B*A for A,B in it.combinations(Y,2)]
        K=sp.Matrix.hstack(*sp.Matrix.vstack(*V).nullspace());L=sp.Matrix.hstack(*sp.Matrix.hstack(*V).T.nullspace())
        rr=random.Random(741+h);cit=None
        for i in range(20):
            u,v=[[rr.randint(-2,2)for _ in range(8)]for _ in range(2)]
            U,W=[sum((x*A for x,A in zip(z,Y)),sp.zeros(9))for z in (u,v)]
            J=U*W-W*U;r=J.rank()
            if r==6:
                cols=J.rref()[1];rows=J[:,list(cols)].T.rref()[1];cit=dict(u=u,v=v,rows=rows,cols=cols,minor=str(J.extract(rows,cols).det()));break
        stable=all(not any(Z*X*K)and not any(Z.T*X.T*L)for Z,X in it.product(V,Y))
        Lst=[];profile=None;half=None
        if stable and K.cols==L.cols==3:
            def eig(U,Y):
                B=[U.gauss_jordan_solve(A*U)[0]for A in Y]
                D=sum((3**j*M for j,M in enumerate(B)),sp.zeros(3));G=[]
                for l,m,L0 in D.eigenvects():
                    for x in L0:
                        ko=U*x;i=next(i for i,v in enumerate(ko)if v)
                        ch=tuple((A*ko)[i]/ko[i]for A in Y)
                        if all(A*ko==q*ko for A,q in zip(Y,ch)):G.append((ch,ko))
                return G
            R0=eig(K,Y);L0=eig(L,[Z.T for Z in Y])
            half=dict(right=[[list(map(str,k)),list(map(str,v))]for k,v in R0],left=[[list(map(str,k)),list(map(str,F.T*v))]for k,v in L0]);profile=dict(pairing=int((L.T*K).rank()),right=len(R0),left=len(L0),characters_right=[list(map(str,k))for k,v in R0],characters_left=[list(map(str,k))for k,v in L0],rightmatrices=[[[str(v)for v in row]for row in K.gauss_jordan_solve(U*K)[0].tolist()]for U in Y],leftmatrices=[[[str(v)for v in row]for row in L.gauss_jordan_solve(U.T*L)[0].tolist()]for U in Y])
            for chi,x in R0:
                for chi2,y in L0:
                    if chi!=chi2 or not x.dot(y):continue
                    O=[None]*3;O[h]=sp.Matrix(chi)/x.dot(y);O[a]=x;O[b]=F.T*y
                    Z=[list(map(str,v))for v in O]
                    Lst.append(Z)
        p=dict(held=h,det=str(F.det()),K=K.cols,L=L.cols,stable=stable,comm=cit,pins=Lst,profile=profile,half=half)
        R.append(p);print(h, profile["pairing"],profile["right"],profile["left"],profile["characters_right"],profile["characters_left"],flush=True)
    with Path('FMM-A1532-L-quotient-half-spectral-pins-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
