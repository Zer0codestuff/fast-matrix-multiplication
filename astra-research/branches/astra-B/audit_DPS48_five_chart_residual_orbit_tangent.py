"""Test whether the 16-term residual tensor's moving five-chart is isotrivial."""
from pathlib import Path
from itertools import product
from flint import fmpq,fmpq_mat,nmod_mat
from fractions import Fraction as F
import numpy as np
from audit_DPS48_five_chart_generic_tangent import diff
from construct_DPS48_two_parameter_surface import mat
from reconstruct_DPS48_full_tangent import get_data,froze
from scout_DPS48_five_chart_residual_transport import choose,null
from scout_DPS48_F37_curve_arithmetic import ref
import json,time,sys

def QJ(T):
    n=8;X=[]
    for i,j,k in product(range(n),repeat=3):
        W=[fmpq(0)]*192
        for u in range(n):
            W[i*n+u]=T[u][j][k];W[64+j*n+u]=T[i][u][k];W[128+k*n+u]=T[i][j][u]
        X.append(W)
    return X
def solve(O,D):
    A=fmpq_mat([x+y for x,y in zip(O,D,strict=True)]);R,k=A.rref();n=len(O[0]);P=[next(j for j in range(R.ncols())if R[i,j])for i in range(k)]
    if not any(j>=n for j in P):
        Z=fmpq_mat(n,len(D[0]))
        for i,j in enumerate(P):
            for m in range(len(D[0])):Z[j,m]=R[i,n+m]
        assert fmpq_mat(O)*Z==fmpq_mat(D)
        return k,[],Z
    return sum(j<n for j in P),[j-n for j in P if j>=n],None
def run():
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());R=[(F(0),F(0),F(0),F(0),F(1))]
    R.extend(tuple(F(v)for v in Q['parameters'])for Q in H['samples'])
    S=sorted(set(range(48))-froze(get_data('201')[0]));L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots']);P,Q=[mat(X)for X in json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())['projectors']]
    Co=[choose([ref[a][j]for j in S])for a in range(3)];assert list(map(len,Co))==[8,8,8]
    tt=time.monotonic();O0=[]
    for q in R:
        U=[fmpq(x.numerator,x.denominator)for x in q];V,D0=diff(H,L,P,Q,U[:4],U[4]);W=[[[V[a][j][i]for i in Co[a]]for j in S]for a in range(3)]
        N=[]
        for d in D0:N.append([[[d[(a*48+j)*16+i]for i in Co[a]]for j in S]for a in range(3)])
        T=[[[sum((X[i]*Y[j]*Z[k]for X,Y,Z in zip(*W,strict=True)),fmpq(0))for k in range(8)]for j in range(8)]for i in range(8)]
        Faces=[]
        for i,j,k in product(range(8),repeat=3):
            Z=[]
            for M in N:
                z=0
                for a in range(3):
                    V0=[M[b]if b==a else W[b]for b in range(3)]
                    z+=sum((X[i]*Y[j]*Z0[k]for X,Y,Z0 in zip(*V0,strict=True)),fmpq(0))
                Z.append(z)
            Faces.append(Z)
        r,k,X0=solve(QJ(T),Faces)
        E=dict(params=list(map(str,q)),original_coordinate_selection=Co,stabilizer_dimension=192-r,directions_outside_orbit=k)
        if X0 is not None:E['operators']=[[str(x)for x in R]for R in X0.tolist()]
        O0.append(E);Path('DPS48-FIVE-CHART-F37-RESIDUAL-ORBIT-TANGENT.json').write_text(json.dumps(O0,indent=2)+chr(10));print({k:v for k,v in E.items()if k!='operators'},time.monotonic()-tt,flush=True)
if __name__=='__main__':run()
