"""Find rationally varying partial intertwiner on the last F37 curve."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mat
from scout_DPS48_mixed_intertwiner import load,flat,fp
from scout_DPS48_F37_curve_arithmetic import values
from synth_DPS48_projector_contexts import L
import json,time,sys
def ff(v):return F(int(v.numerator),int(v.denominator))
def run(T):
    name,W=next((nam,X)for nam,X in load()if nam[:2]==('F37',3))
    D=flat(values(W,T),sorted(L),0,1);N=512;X=[];p=65521
    for M in D:
        for i,j in product(range(16),repeat=2):
            R=[0]*N
            for z in range(16):
                R[16*i+z]=M[z,j]
                R[256+16*j+z]=-M[i,z]
            X.append(R)
    R,k=fp(X).transpose().rref()
    assert k==510
    ids=[next(j for j in range(len(X))if R[i,j])for i in range(k)]
    Q,k1=fmpq_mat([X[i]for i in ids]).rref();assert k==k1
    piv=[next(j for j in range(N)if Q[i,j])for i in range(k)]
    K=[]
    for j in set(range(N))-set(piv):
        f=[fmpq(0)]*N;f[j]=fmpq(1)
        for i,h in enumerate(piv):f[h]=-Q[i,j]
        M0=fmpq_mat(16,16,f[:256]);M1=fmpq_mat(16,16,f[256:])
        for S in D:assert M0*S==S*M1.transpose()
        K.append((j,M0,M1))
    print(T,[(j,str(A.charpoly()),str(B.charpoly()))for j,A,B in K],flush=True)
    U=next((j,A,B)for j,A,B in K if A!=fmpq_mat(16,16)and A.charpoly()!=B.charpoly() or any(A[i,j]for i,j in product(range(16),repeat=2)if i!=j))
    j,A,B=U;V=dict(t=str(T),basis_free=j,chosen=[[str(x) for x in M.entries()]for M in (A,B)])
    return V
if __name__=='__main__':
    tt=[F(w)for w in sys.argv[1:]] or [F(2,7),F(1,3),F(-1,4),F(-1,3)]
    O=[]
    for t in tt:
        O.append(run(t));Path('DPS48-F37-MOVING-PARTIAL-OPERATOR-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
