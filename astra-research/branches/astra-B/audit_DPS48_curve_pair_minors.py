"""Exact minors bound pair-span rank losses across all real/complex points of a DPS curve."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mat
from random import Random
import json,time,sys
from scout_DPS48_mixed_intertwiner import load
from replay_DPS48_fixed_leg_linear_lead import fq
from scout_DPS48_F37_curve_arithmetic import ref
from synth_DPS48_projector_contexts import P,L,mm
from slp_tools import tensor_ok

def projector(tshift=True):
    # x=t−1, both polynomial primitives before normalization.
    W=[]
    for r,V in enumerate(zip(*ref,strict=True)):
        S=[]
        for a,u in enumerate(V):
            if a==2 or r not in L:
                S.append([((x,), (F(1),))for x in u]);continue
            v=mm(P[a],u)
            if a==0:S.append([((x,x-y),(F(1),F(1)))for x,y in zip(u,v,strict=True)])
            else:S.append([((x,y),(F(1),))for x,y in zip(u,v,strict=True)])
        W.append(S)
    return ('projector',1),W

def prim(R):
    X=[(fq(a),fq(b))for a,b in R];den=fmpq_poly([1])
    for a,b in X:
        if a:den=(den*b)//den.gcd(b)
    P=[a*(den//b) if a else a for a,b in X];g=fmpq_poly([])
    for v in P:
        if v:g=g.gcd(v) if g else v
        if g.degree()==0:break
    assert g
    U=[v//g for v in P]
    cc=next(y for v in U for y in v.coeffs()if y)
    return [v/cc for v in U]

def fmod(x,p):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
def minor(X,at,seed):
    rng=Random(seed);rows=list(range(len(X)));rng.shuffle(rows);p=65521
    a,b=at.numerator,at.denominator
    Z=[[fmod(x(fmpq(a,b)),p)for x in X[i]]for i in rows];R,k=nmod_mat(Z,p).transpose().rref()
    if k!=48:return None
    ids=[rows[next(j for j in range(len(X))if R[i,j])]for i in range(48)]
    return ids,det([X[i][:]for i in ids])

def det(X):
    n=len(X);den=fmpq_poly([1]);sign=1
    zero=fmpq_poly([])
    for k in range(n-1):
        cand=min(((X[i][j].degree(),i,j)for i in range(k,n)for j in range(k,n)if X[i][j]),default=None)
        if cand is None:return zero
        _,a,b=cand
        if a!=k:X[a],X[k]=X[k],X[a];sign=-sign
        if b!=k:
            for R in X:R[b],R[k]=R[k],R[b]
            sign=-sign
        pp=X[k][k]
        for i in range(k+1,n):
            q=X[i][k]
            for j in range(k+1,n):
                num=pp*X[i][j]-q*X[k][j]
                if not num:X[i][j]=zero;continue
                h,z=divmod(num,den)
                assert not z
                X[i][j]=h
        den=pp
    return sign*X[-1][-1]

def main():
    S=[projector(),*list(load())];W0=[];tm=time.monotonic()
    for name,W in S:
        if len(sys.argv)>1 and sys.argv[1] not in str(name):continue
        P0=[[prim(S)for S in R]for R in W];V=dict(curve=name,modes=[])
        for a,b in ((0,1),(1,2),(0,2)):
            X=[[R[a][i]*R[b][j]for R in P0]for i,j in product(range(16),repeat=2)]
            H=fmpq_poly();ms=[]
            for j in range(5):
                o=minor(X,F(0)if j%2==0 else F(2,7),j+43813)
                if o is None:continue
                ids,g=o
                assert g
                H=g if not H else H.gcd(g)
                ms.append(dict(rows=ids,determinant=[str(v)for v in g.coeffs()]))
                if H.degree()==0:break
            if not H:continue
            cand=H.factor();roots=[];other=[]
            for P,m in cand[1]:
                if P.degree()==1:roots.append((str(-P[0]/P[1]),m))
                else:other.append(dict(poly=[str(v)for v in P.coeffs()],mult=m))
            info=dict(modes=(a,b),gcd=[str(v)for v in H.coeffs()],candidate_linear=roots,candidate_high=other,minors=ms)
            V['modes'].append(info);print(name,(a,b),[len(s['determinant'])-1 for s in ms],roots,[len(q['poly'])-1 for q in other],time.monotonic()-tm,flush=True)
        W0.append(V)
        dest='DPS48-CURVE-PAIR-MINORS'+('-'+sys.argv[1].replace(' ','_')if len(sys.argv)>1 else '')+'.json'
        Path(dest).write_text(json.dumps(W0,indent=2)+'\n')
if __name__=='__main__':main()
