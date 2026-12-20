"""Release two Segre cross-coordinates of the exact five-parameter DPS chart."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
import numpy as np
from scout_DPS48_four_and_five_params import target
import json,time,sys
def run():
    p=65521
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes())
    X=np.zeros((2,4,48,16),dtype=np.int64)
    def fm(z):u=F(z);return u.numerator*pow(u.denominator,-1,p)%p
    for a,U in enumerate(H['numerators'][:2]):
        for r,R in enumerate(U):
            for i,V in enumerate(R):
                for *g,w in V:
                    u,v=g[2*a:2*(a+1)];X[a,2*u+v,r,i]=fm(w)
    T=target(0,1,2)
    def make(A,B):return np.einsum('ri,rj->ijr',A,B,dtype=np.int64,optimize=True).reshape(256,48)%p
    A,B=X[:,0];Y=make(A,B);I,r=nmod_mat(Y.T.tolist(),p).rref();assert r==48
    co=[next(j for j in range(256)if I[i,j])for i in range(48)];rest=[i for i in range(256)if i not in co];U=nmod_mat(Y[co].tolist(),p).inv();D=U*nmod_mat([T[i]for i in co],p);C=np.asarray(D.tolist(),dtype=np.int64)
    V=np.asarray(U.tolist(),dtype=np.int64);Q=(Y[rest]@V)%p
    M=[]
    for a,b in ((X[0,3],B),(A,X[1,3])):
        Z=make(a,b)@C%p
        R=(Z[rest]-Q@Z[co])%p;M.append(R.ravel())
    R=nmod_mat(np.array(M).T.tolist(),p);r=R.rank()
    print('first-order obstruction rank',r,flush=True)
    S=dict(prime=p,rank=r,active_coordinates=2)
    if r<2:
        K=R.nullspace()[0].tolist();print(K)
        S['nullspace']=K
    if r<2:
        values=[]
        for i,j in product(range(-2,3),repeat=2):
            B0=(A+i*X[0,3])%p;B1=(B+j*X[1,3])%p;Z=make(B0,B1)
            G=nmod_mat([R+T0 for R,T0 in zip(Z.tolist(),T,strict=True)],p).rank()
            values.append([i,j,G])
        S['sieve']=values
    Path('DPS48-SEGRE-RELEASE-SCOUT.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':run()
