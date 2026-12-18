"""Exact tensor second-order obstruction modulo a sound prime for each extra tangent."""
from collections import Counter
import json
from pathlib import Path
import numpy as np
from packet_18_exact_infinitesimal_lifts import rational_chart,from_entries,tensor_coeffs,prod,pos,mod,T,sha
from flint import nmod_mat

def fm(A):return nmod_mat(A.shape[0],A.shape[1],A.ravel().tolist(),mod)
def arr(A):return np.array([[int(A[i,j]) for j in range(A.ncols())] for i in range(A.nrows())],dtype=np.int64)
def main():
    den,A=rational_chart()
    V=json.load(open('packet_18_tangent_quotient_result.json'))['extra_tangent_witnesses_mod_prime']
    sh=[len(H) for H in A[0]]
    L=pos();K=[]
    for j,k,h in L:
        U=A[j].copy();U[k]=np.zeros(sh[k],dtype=np.int64);U[k][h]=den if k==2 else 1
        K.append(prod(*U).ravel())
    H=np.array(K,dtype=np.int64).T
    X=fm(H%mod)
    J,r=X.rref()
    rr=[]
    for j in range(r):
        r0=next(i for i in range(J.ncols()) if J[j,i]);rr.append(r0)
    QQ,r2=X.transpose().rref();assert r==r2
    cc=[next(i for i in range(QQ.ncols()) if QQ[j,i]) for j in range(r)]
    A0=fm(H[np.ix_(cc,rr)]%mod);R=A0.inv()
    M=H[:,rr]%mod
    out=[]
    for j,v in enumerate(V):
        D=from_entries(v,den,A)
        U=tensor_coeffs(A,D);assert not U[1].any()
        q=-U[2].ravel()%mod
        z=arr(R*fm(q[cc,None]))[:,0]
        d=(M@z-q)%mod
        record=dict(direction=j,quadratic_nonzero=int(np.count_nonzero(U[2])),second_order_feasible=not d.any(),
                    exact_quadratic_obstruction=(int(np.count_nonzero(d)) if d.any() else 0))
        out.append(record);print(record,flush=True)
    Path('packet_18_second_order_result.json').write_text(json.dumps(dict(rank=r,modulus=mod,directions=out),indent=2)+'\n')
if __name__=='__main__':main()
