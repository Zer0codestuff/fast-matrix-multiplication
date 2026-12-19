"""Exact conic exchanges of 3 x 2 x 2 subtensors of Ballard-type seeds."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,Poly,eye,symbols,zeros,simplify,sqrt
import argparse,sys,json,math,numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_GL_two_mixed_family import terms,create
def co(A,cols=None):
 if cols is None:cols=list(A.rref()[1])
 R=A[:,cols];r=list(R.T.rref()[1]); L=R[r,:].inv()*A[r,:]
 assert R*L==A
 return R,L
def coord(F,g):
 if F.row_join(g).rank()>F.cols:return
 return F.gauss_jordan_solve(g)[0]
def detect(T):
    C=[]
    for J in combinations(range(23),3):
        F=[Matrix(T[list(J),m].tolist()).T for m in range(3)]
        N=[co(A) for A in F];Dim=[r.cols for r,L in N]
        if sorted(Dim)!=[2,2,3]:continue
        z=Dim.index(3)
        (A,a0),(B,b0),(C0,c0)=[N[(z+i)%3] for i in range(3)]
        M=Matrix.hstack(*[Matrix(list(b0[:,j]*c0[:,j].T)) for j in range(3)])
        assert M.rank()==3
        NA=Matrix(2,2,list(M.T.nullspace()[0]))
        if NA.rank()==2:curve='smooth'
        else:curve='two-rulings'
        X,Z,y0=symbols('X Z h')
        new=[];direct=[]
        for j in range(23):
         if j in J:continue
         U0,U1,U2=[coord(D,Matrix(T[j,(z+r)%3].tolist())) for r,D in enumerate((A,B,C0))]
         Dr=None;rankker=0;ker0=None
         if U0 is not None:
             p=(a0.inv()*U0).T
             assert any(p)
             v,w=[Matrix(2,2,list(M*f)) for f in p.nullspace()]
             f=Poly((X*v+Z*w).det(),X,Z,domain='QQ')
             A1,A2,A3=[f.coeff_monomial(X**2),f.coeff_monomial(X*Z),f.coeff_monomial(Z**2)]
             D0=A2**2-4*A1*A3
             if f.is_zero:kind='rational-line'
             elif D0==0:kind='only-one-point'
             elif D0<0:kind='complex-distinct'
             elif sqrt(D0).is_Rational:kind='rational-distinct'
             else:kind='real-quadratic'
             Dr=kind;ker0=(p,kind)
             new.append(dict(slot=j,leg=z,condition=kind,disc=str(D0),restriction=str(f.as_expr())))
         if U1 is not None:new.append(dict(slot=j,leg=(z+1)%3,condition='rational'))
         if U2 is not None:new.append(dict(slot=j,leg=(z+2)%3,condition='rational'))
         if U1 is not None and U2 is not None:
             L=Matrix(list(U1*U2.T))
             if M.row_join(L).rank()==3:direct.append(dict(slot=j,legs=[(z+1)%3,(z+2)%3],condition='rational'))
         if ker0 and ker0[1]!='only-one-point':
             p=ker0[0]
             if U1 is not None:
                Y=U1.T*NA
                for c in Y.nullspace():
                    L=M.gauss_jordan_solve(Matrix(list(U1*c.T)))[0]
                    if (p*L)[0]:direct.append(dict(slot=j,legs=[z,(z+1)%3],condition=Dr));break
             if U2 is not None:
                Y=(NA*U2).T
                for b in Y.nullspace():
                    L=M.gauss_jordan_solve(Matrix(list(b*U2.T)))[0]
                    if (p*L)[0]:direct.append(dict(slot=j,legs=[z,(z+2)%3],condition=Dr));break
        row=dict(triple=J,three_dim_mode=z,curve=curve,contacts=new,direct=direct)
        C.append(row);print(J,z,curve,len(new),'direct',len(direct),flush=True)
    return C
O={}
for seed0,T in [('original',terms),('nine_contacts',create(0,0,-1)),('six_contacts',create(-2,0,-1))]:
 print('seed',seed0,flush=True)
 O[seed0]=detect(T)
 Path(a.out).write_text(json.dumps(O,default=str,indent=2))
