"""Look for a moving projective GL residual isomorphism through the five-variable chart."""
from pathlib import Path
from fractions import Fraction as F
import json,time,sys
from itertools import product
from flint import fmpq,fmpq_mat
from construct_DPS48_two_parameter_surface import mat
from scout_DPS48_F37_curve_arithmetic import ref
from scout_DPS48_five_chart_arithmetic import A,B,C,evaluate
from scout_DPS48_mixed_intertwiner import load
from reconstruct_DPS48_full_tangent import get_data,froze
from construct_DPS48_partial_projector_curve import term
def null(M):
    R,k=M.rref();n=R.ncols();piv=[next(i for i in range(n)if R[j,i])for j in range(k)]
    L=[]
    for i in sorted(set(range(n))-set(piv)):
        v=[fmpq(0)]*n;v[i]=fmpq(1)
        for j,k0 in enumerate(piv):v[k0]=-R[j,i]
        L.append(v)
    return L,k,piv
def choose(W):
    R,k=mat(W).rref();return [next(j for j in range(16)if R[i,j])for i in range(k)]
def frame(A,B):
    ai=choose(A);bi=choose(B);a,b=len(ai),len(bi)
    if a!=b:return (a,b),None,None
    T=[]
    for r,(u,v)in enumerate(zip(A,B,strict=True)):
        for i,k in enumerate(bi):
            W=[0]*(a*b+len(A));W[a*i:a*(i+1)]=[u[j]for j in ai];W[a*b+r]=-v[k];T.append(W)
    W,z,c=null(mat(T));V=[]
    for X in W:
        M=fmpq_mat(a,b,X[:a*b]);V.append(M)
        if M.rank()==a:
            assert all(X[a*b+r]for r in range(len(A)))
            return (a,b),len(W),(M,X[a*b:],ai,bi)
    return (a,b),len(W),None
def run():
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());R=[(F(0),F(0),F(0),F(0),F(1))]
    R.extend(tuple(F(v)for v in Q['parameters'])for Q in H['samples']);S=sorted(set(range(48))-froze(get_data('201')[0]))
    out=[];tt=time.monotonic()
    for z in R:
        V=[evaluate(W,z[:4],z[4],i)for i,W in enumerate((A,B,C))]
        for T in (S,):
            K=[frame([ref[a][j]for j in T],[V[a][j]for j in T])for a in range(3)]
            R1=dict(params=list(map(str,z)),spans=[R for R,_,_ in K],map_nullities=[n for _,n,_ in K])
            if all(Q is not None for _,_,Q in K):
                gg=[g for _,_,(_,g,_,_)in K];v=[g*h*i for g,h,i in zip(*gg,strict=True)]
                R1.update(scale_products=[str(w)for w in v],constant=len(set(v))==1)
            out.append(R1);print(R1,time.monotonic()-tt,flush=True)
        Path('DPS48-FIVE-CHART-F37-RESIDUAL-TRANSPORT-SCOUT.json').write_text(json.dumps(out,indent=2)+chr(10))
if __name__=='__main__':run()
