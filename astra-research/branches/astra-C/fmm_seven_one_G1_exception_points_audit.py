"""Audit C291 by exact restricted affine solve, then replay commutator identity."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,QQ,factor,lcm,Poly
from sympy.polys.matrices import DomainMatrix
import argparse, json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
a=P.parse_args()
P2=['C-FMM-290-G1-commutation-free-1_0.json',
    'C-FMM-292-G1-exception-1_-2_3.json','C-FMM-292-G1-exception-0_1.json']
O=[]
for filename in P2:
 x0=json.loads(Path(filename).read_text());q=Rational;F=QQ
 assert x0['unit'] and x0['free_Q'] and x0['exact_degree']==2 and x0['gauge']=='1,0,0,1'
 e1,e2=map(q,x0['ell'].split(','))
 # Numerical coordinate names: p,q,h,E12,E21,X1,X2,Y1,Y2.
 def E(i,j):return eye(3)[:,i]*eye(3)[j,:]
 B=[E(0,0)+E(1,1),E(2,2),E(0,0)-E(1,1),E(0,1),E(1,0),E(0,2),E(1,2),E(2,0),E(2,1)]
 U=Matrix([0,0,1,0,0,e1,e2,0,0])
 V=Matrix([0,0,-2,q(-3,4),1,-2*e1,-2*e2,0,0]);W=-U-V
 ga=q(2,3)
 pi=eye(9)[:,0];rho=eye(9)[:,1]
 S=[pi+U,pi+V,pi+W]
 T={(i,j,k):(B[i]*B[j]*B[k]).trace() for i,j,k in product(range(9),repeat=3)}
 def cyc(co,p):
     return sum(co[0][p[i]]*co[1][p[(i+1)%3]]*co[2][p[(i+2)%3]] for i in range(3))
 M=Matrix([[T[0,i,j]-ga*cyc(S,(0,i,j)) for j in range(2,9)] for i in range(2,9)])
 I=x0['coordinates']['P_basis'];J=x0['coordinates']['Q_basis']
 Lc=M[:,J];basis=Lc[I,:];Rc=basis.inv()*M[I,:]
 def D(A):return DomainMatrix.from_Matrix(A).convert_to(F)
 assert D(Lc*Rc-M).is_zero_matrix
 P0=[zeros(2,1).col_join(Lc[:,i]) for i in range(4)]
 P1=[zeros(2,1).col_join(Rc[i,:].T) for i in range(4)]
 Q0=[eye(9)[:,i] for i in (7,8)]
 Q1=[eye(9)[:,i] for i in (5,6)]
 fixed=[(ga,S),(q(1,3),[rho]*3)]+[(1,[pi,P0[i],P1[i]]) for i in range(4)]+[(1,[rho,Q0[i],Q1[i]]) for i in range(2)]
 var=[(f,g) for f,g in product(P0,P1)]+[(f,g) for f,g in product(Q0,Q1)]
 coords=[(i,j,k) for i,j,k in product(range(9),repeat=3) if (i,j,k)<=min((j,k,i),(k,i,j))]
 unit=eye(9)
 Mat=Matrix([[cyc((unit[:,h],f,g),p) for f,g in var for h in range(2,9)] for p in coords])
 R=Matrix([T[p]-sum(c*cyc(U,p) for c,U in fixed) for p in coords])

 nv=Mat.cols;Rr,piv=D(Mat.row_join(R)).rref();assert nv not in piv
 S0=Rr.to_list();free=sorted(set(range(nv))-set(piv));assert len(free)==37
 aff=[]
 for j in range(nv):
    if j in free:aff.append({1+free.index(j):F.one})
    else:
        z=S0[list(piv).index(j)];r={0:z[nv]} if z[nv] else {}
        for k,f in enumerate(free):
            if z[f]:r[k+1]=-z[f]
        aff.append(r)
 MM=[[[aff[(4*i+j)*7+h] for j in range(4)] for i in range(4)] for h in range(7)]
 H={}
 def madd(x,y,coeff):
    for i,a0 in x.items():
        for j,b0 in y.items():
            w=tuple(sorted((i,j)));r=H.get(w,F.zero)+coeff*a0*b0
            if r:H[w]=r
            else:H.pop(w,None)
 for Q0 in x0['certificate']:
    i,j,k,l=Q0['eq'];c=F(Q0['coeff']);assert not any(Q0['monomial'])
    A0=MM[i];B0=MM[j]
    for v in range(4):
        madd(A0[k][v],B0[v][l],c);madd(B0[k][v],A0[v][l],-c)
 assert H=={(0,0):F.one}
 O.append(dict(ell=x0['ell'],affine=len(free),identity_terms=len(x0['certificate']),constant=1))
 print(O[-1],flush=True)
Path(a.out).write_text(json.dumps(O,indent=2))
