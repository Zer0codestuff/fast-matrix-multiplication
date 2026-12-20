"""Look for small exact-motivated F37 tangent packets at generic five-chart points."""
from pathlib import Path
from fractions import Fraction as F
import json,time,sys
from itertools import product
from flint import nmod_mat
import numpy as np
from construct_DPS48_partial_projector_curve import term
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_F37_curve_arithmetic import ref,values
from scout_DPS48_five_chart_arithmetic import A,B,C,evaluate
p=65521
def fm(z):return z.numerator*pow(z.denominator,-1,p)%p
def local(V,S):
    N=len(S);J=np.zeros((4096,48*N),dtype=np.int64)
    A=np.asarray([[[fm(x)for x in V[a][j]]for j in S]for a in range(3)],dtype=np.int64)
    ix=np.arange(16);norm=[]
    for r in range(N):
        X,Y,Z=A[:,r]
        for j,k in product(range(16),repeat=2):
            J[256*ix+16*j+k,16*r+ix]=Y[j]*Z[k]%p
            J[256*j+16*ix+k,16*N+16*r+ix]=X[j]*Z[k]%p
            J[256*j+16*k+ix,32*N+16*r+ix]=X[j]*Y[k]%p
        for a in range(2):norm.append(16*N*a+16*r+int(np.flatnonzero(A[a,r])[0]))
    cols=sorted(set(range(48*N))-set(norm))
    return len(cols)-nmod_mat(J[:,cols].tolist(),p).rank()
def run():
    J=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());R=[(F(0),F(0),F(0),F(0),F(1))]
    R.extend(tuple(F(v)for v in Q['parameters'])for Q in J['samples'][:2]);N=[]
    B0=[term(W)for W in zip(*ref,strict=True)];P=[]
    for name,W in list(load())[:4]:
        V=values(W,F(2,7));P.append((name,[i for i,X in enumerate(zip(*V,strict=True))if term(X)!=B0[i]]))
    P.append(('F37-full',sorted(set(i for t,R0 in P for i in R0))))
    tt=time.monotonic()
    for z in R:
        V=[evaluate(W,z[:4],z[4],i)for i,W in enumerate((A,B,C))]
        out=[]
        for name,S in P:
            d=local(V,S);out.append(dict(packet=name,slots=S,tangent_upper=d))
        R1=dict(params=list(map(str,z)),results=out);N.append(R1)
        print(z,[(q['packet'],len(q['slots']),q['tangent_upper'])for q in out],time.monotonic()-tt,flush=True)
        Path('DPS48-FIVE-CHART-F37-SUPPORT-TANGENTS.json').write_text(json.dumps(N,indent=2)+chr(10))
if __name__=='__main__':run()
