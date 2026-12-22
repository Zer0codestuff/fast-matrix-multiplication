"""Interrogate exact inverse pairing in the 11-rank four-way flattening."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1823_affine_near_block_koszul_robustness import rr
def ker(A,n):
 U=A.nullspace()
 return sp.Matrix.hstack(*U)if U else sp.zeros(n,0)
def main():
 R=[]
 for P in json.loads(Path('FMM-A1835-exceptional-near-four-way-flattening-result.json').read_text()):
    A,B,C,D=[sp.Matrix(M).applyfunc(sp.Rational)for M in P['new']];n,m=A.shape
    F=A.row_join(B).col_join(C.row_join(D));rr0=rr(F);assert rr0==11
    LU=ker(F.T,2*n).T;LV=ker(F,2*m).T
    X=ker(LU[:,:n].col_join(LU[:,n:]),n);Y=ker(LV[:,:m].col_join(LV[:,m:]),m)
    J=list(F.rref()[1]);I=list(F[:,J].T.rref()[1]);G=F.extract(I,J).inv()
    Z=[]
    for p,q in it.product(range(2),repeat=2):
       X0=sp.zeros(2*n,X.cols);X0[p*n:(p+1)*n,:]=X
       Y0=sp.zeros(2*m,Y.cols);Y0[q*m:(q+1)*m,:]=Y
       Z.append(Y0[J,:].T*G*X0[I,:])
    assert len(Z)==4
    print(P['E'],'X',X,'Y',Y,flush=True)
    for (p,q),W in zip(it.product(range(2),repeat=2),Z):print(p,q,'matrix',W,'rank',rr(W),flush=True)
    # Can even a single saturated off-diagonal atom exist?
    O=[]
    for h in range(X.cols):
       ax=sp.eye(X.cols)[:,h]
       rows=(Z[1]*ax).T.col_join((Z[2]*ax).T)
       V=ker(rows,Y.cols)
       O.append([h,rr(rows),not ((Z[0]*ax).T*V).is_zero_matrix,not ((Z[3]*ax).T*V).is_zero_matrix])
    print('sample',O,flush=True)
    R.append(dict(E=P['E'],pairing=[[[str(z)for z in R0]for R0 in W.tolist()]for W in Z],dimX=X.cols,dimY=Y.cols))
 with Path('FMM-A1844-saturated-off-diagonal-pairing-obstruction-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
