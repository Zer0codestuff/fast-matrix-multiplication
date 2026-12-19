"""Generate exact HK11 outer spaces by shearing at shared middle directions."""
import argparse,glob,json
from itertools import combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_involution_hk_circuit import dense_source
from fmm_involution_hk_segre_verify import affspan

def space(X,Z):
    return Matrix(np.einsum('ia,ic->iac',X,Z).reshape(11,36).tolist())

def run(maps,lim):
    seen={};out=[]
    for f,X,Y,Z,H in maps:
        G=space(X,Z).rref()[0]
        seen[tuple(G)]=f
    for f,X,Y,Z,H in maps:
        for i,j in combinations(range(11),2):
            k=np.flatnonzero(Y[i])[0];s=Y[j,k] / Y[i,k]
            if s not in (-1,1) or not np.array_equal(Y[j],s*Y[i]):continue
            baseC=Z.copy();baseY=Y.copy();baseC[j]*=int(s);baseY[j]=baseY[i]
            for a,b in ((i,j),(j,i)):
                for t in (1,-1,2)[:lim]:
                    A=X.copy();C=baseC.copy()
                    A[b]+=t*A[a];C[a]-=t*C[b]
                    assert np.array_equal(np.einsum('ia,ib,ic->abc',A,baseY,C),H), (f,i,j,a,b,t)
                    G=space(A,C)
                    rr,pp=G.rref();assert len(pp)==11
                    key=tuple(rr)
                    if key in seen:continue
                    seen[key]=(f,i,j,a,b,t)
                    out.append(dict(src=f,needs_middle=[i,j],shear=[a,b,t],checked_coefficients=144,
                                    A=A.tolist(),Y=baseY.tolist(),C=C.tolist()))
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=3);a=P.parse_args()
    M=[(Path(f).name,*dense_source(f)) for f in sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))]
    out=run(M,a.limit)
    Path(a.out).write_text(json.dumps(out,indent=2));print('new exact 11-spans:',len(out))
