"""Linear stabilizer of the residual tensor, projected to the quotient-direction orbit."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from fmm_a1334_independent_spectral_pin_replay import readtensor
def main():
 H=json.loads(Path('FMM-A1336-common-line-substitution-result.json').read_text())['51'][0]
 d=H['residual_shape']; X=readtensor(H['residual']);I=list(it.product(*(range(v)for v in d)));D={t:i for i,t in enumerate(I)}
 E=[(h,i,j)for h,n in enumerate(d)for i,j in it.product(range(n),repeat=2)]
 V=co.defaultdict(dict)
 for l,(h,i,j)in enumerate(E):
    for t,c in X.items():
        if t[h]!=j:continue
        u=D[(*t[:h],i,*t[h+1:])]
        V[u][l]=sp.QQ.convert(c)
 M=DomainMatrix.from_dod(dict(V),(len(I),len(E)),sp.QQ)
 W=M.nullspace().to_Matrix()
 print('stabilizer dim',W.rows,flush=True)
 x=sp.symbols('b:7');R=[]
 for h in (1,2):
    Q=[sp.Matrix(d[h],d[h],list(row))for row in W[:,[i for i,t in enumerate(E)if t[0]==h]].tolist()]
    N=[u.reshape(d[h]**2,1)for u in Q];Z=sp.Matrix.hstack(*N);js=list(Z.rref()[1]);Q=[Q[j]for j in js]
    A=sp.Matrix.hstack(*(u*sp.Matrix(x)for u in Q))
    print(h,'projected',len(Q),'generic orbit',A.rank(),flush=True)
    for u in Q:
        print('direction',[(i,j,str(u[i,j]))for i,j in it.product(range(d[h]),repeat=2)if u[i,j]],flush=True)
    R.append(dict(h=h,mats=[u.tolist()for u in Q]))
 with Path('FMM-A1344-width12-residual-linear-stabilizer-result.json').open('x')as file:json.dump(R,file,default=str)
if __name__=='__main__':main()
