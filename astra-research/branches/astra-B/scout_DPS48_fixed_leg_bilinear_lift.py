"""Solve mixed C-coefficients when demanding one physical leg fixed at DPS201."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
import numpy as np
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_transported_pair_mixing import compose,d1
from scout_DPS48_four_and_five_params import target,free,mvalue,fm,p
import json,time,sys

def coeff(V):
    R=d1(V);return [np.array([fm(x)for x in R[768*a:768*(a+1)]],dtype=np.int64).reshape(48,16)for a in range(3)]
def make(X,Y):return np.einsum('ri,rj->ijr',X,Y,dtype=np.int64,optimize=True).reshape(256,48)%p
def main():
    H=list(load());name,W=H[4]
    E={q['candidate']:q for q in json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes())if q.get('exact')}
    A0=compose(W,E[8]);A1=compose(W,E[11]);B0=W;B1=compose(A1,E[8])
    pts=[(0,A0,A1),(1,B0,B1)];out=[];tm=time.monotonic()
    for f,S,T in pts:
        g=1-f;A=np.asarray(mvalue(W,F(0)),dtype=np.int64)
        F0,G,C=A[f],A[g],A[2];V=coeff(S);U=coeff(T)
        O=make(F0,C)
        R,k=nmod_mat(O.T.tolist(),p).rref();assert k==48
        co=[next(j for j in range(256)if R[i,j])for i in range(k)]
        rest=[i for i in range(256)if i not in co];I=np.array(nmod_mat(O[co].tolist(),p).inv().tolist(),dtype=np.int64)
        Q0=np.zeros((208,256),dtype=np.int64)
        Q0[np.arange(208),rest]=1
        Q0[:,co]=(-O[rest]@I)%p
        assert not np.any(Q0@O%p)
        d=((make(F0,V[2])@U[g]+make(F0,U[2])@V[g])%p)
        RHS=-(Q0@d)%p
        T0=np.zeros((208,16,768),dtype=np.int64)
        for r,i in product(range(48),range(16)):
            T0[:,:,16*r+i]=np.outer(Q0[:,i::16]@F0[r]%p,G[r])%p
        Q1=np.concatenate((T0.reshape(208*16,768),RHS.reshape(208*16,1)),axis=1)
        R,k=nmod_mat(Q1.tolist(),p).rref()
        piv=[next(j for j in range(769)if R[i,j])for i in range(k)]
        O0=dict(fixed_leg=f,mixed_linear_rank=k,compatible=768 not in piv)
        if O0['compatible']:
            F1=np.zeros(768,dtype=np.int64)
            for i,j in enumerate(piv):F1[j]=int(R[i,768])
            F1=F1.reshape(48,16)
            assert not np.any((np.einsum('krj,j->kr',T0,F1.ravel(),optimize=True)-RHS)%p)
            tests=[]
            for x,y in ((F(2,7),F(1,3)),(F(1,3),F(2,7)),(F(-1,4),F(-1,3))):
                C1=(C+fm(x)*V[2]+fm(y)*U[2]+(fm(x)*fm(y)%p)*F1)%p
                r,_=free(F0.tolist(),C1.tolist(),f,2,g);tests.append(r)
            O0.update(bilinear_ranks=tests,mixed_nonzeros=int(np.count_nonzero(F1)),correction=F1.tolist())
        print({i:v for i,v in O0.items()if i!='correction'},time.monotonic()-tm,flush=True);out.append(O0)
    Path('DPS48-FIXED-LEG-BILINEAR-MIXED-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
