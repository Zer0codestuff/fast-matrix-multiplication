"""Effective intertwiner algebra on the 24-product partial tensor."""
from fractions import Fraction as F
from pathlib import Path
from flint import fmpq_mat
from itertools import product
import sys,json,time
from reconstruct_DPS48_full_tangent import get_data
from scout_DPS48_partial_stabilizer import solve

def basis(V):
    R,k=fmpq_mat(V).transpose().rref();P=[next(i for i in range(len(V))if R[r,i])for r in range(k)]
    U=[V[i]for i in P];A,t=solve(list(zip(*U,strict=True)),list(zip(*V,strict=True)))
    assert t==k
    return U,A

def run(name):
    J=json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes());L=J['partial_slots'];A,D=get_data(name)
    U,M=basis([A[0][j]for j in L]);V,N=basis([A[1][j]for j in L]);a=len(U);b=len(V);X=[]
    for c in range(16):
        W=M.transpose()*fmpq_mat([[A[2][r][c] if u==v else 0 for u,v in ((u,k)for k in range(len(L)))]for u,r in enumerate(L)])*N
        for i,j in product(range(a),range(b)):
            Q=[0]*(a*a+b*b)
            for k in range(a):Q[i*a+k]=W[k,j]
            for k in range(b):Q[a*a+j*b+k]=-W[i,k]
            X.append(Q)
    R,s=fmpq_mat(X).rref();d=a*a+b*b;cols=[next(i for i in range(d)if R[j,i])for j in range(s)]
    Z=[]
    for i in range(d):
        if i in cols:continue
        X=[0]*d;X[i]=1
        for l,j in enumerate(cols):X[j]=-R[l,i]
        T=fmpq_mat([X[a*i:a*(i+1)]for i in range(a)]);S=fmpq_mat([X[a*a+b*i:a*a+b*(i+1)]for i in range(b)])
        Z.append(dict(A=[[str(T[i,j])for j in range(a)]for i in range(a)],B=[[str(S[i,j])for j in range(b)]for i in range(b)],charpoly=[str(T.charpoly()),str(S.charpoly())]))
    J0=dict(source=name,slots=L,span_dimensions=(a,b),algebra_dimension=d-s,basis=Z,scope='exact intertwiner algebra on the physical partial sum, after restricting to span of selected factors')
    Path('DPS48-PARTIAL-INTERTWINER-ALGEBRA.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k!='basis'else [S['charpoly']for S in v]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else '201')
