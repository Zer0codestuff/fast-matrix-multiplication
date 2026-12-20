"""Exact bivariate 48×48 determinant certificates for the two DPS surfaces."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
from flint import nmod_mat,fmpq_mpoly_ctx,fmpq_poly,fmpq
import json,time,sys
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_surface_puiseux_limits import build
from audit_DPS48_curve_pair_minors import fmod

ctx=fmpq_mpoly_ctx.get(('s','t'));S,T=ctx.gens()
def mono(a,t):return ctx.from_dict({(i,t):v for i,v in enumerate(a.coeffs())if v})
def normalized(B):
    K=[]
    for X in B:
        Z=[]
        for Y in X:
            U=[]
            mi=min(t for W in Y for a,b,t in W if a)
            for W in Y:U.append(sum((mono(a,t-mi)for a,b,t in W if a),ctx.constant(0)))
            g=None
            for v in U:
                if v:g=v if g is None else g.gcd(v)
            Z.append([v//g if v else v for v in U])
        K.append(Z)
    return K

def det(X):
    n=len(X);den=ctx.constant(1);sig=1
    zero=ctx.constant(0)
    for k in range(n-1):
        cand=min(((X[i][j].total_degree(),len(X[i][j]),i,j)for i in range(k,n)for j in range(k,n)if X[i][j]),default=None)
        if cand is None:return zero
        _,__,a,b=cand
        if a!=k:X[a],X[k]=X[k],X[a];sig=-sig
        if b!=k:
            for R in X:R[b],R[k]=R[k],R[b]
            sig=-sig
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
    return sig*X[-1][-1]

def minor(X,s,t,seed):
    rng=Random(seed);rows=list(range(len(X)));rng.shuffle(rows);p=65521
    Z=[[fmod(x(s,t),p)for x in X[i]]for i in rows];R,k=nmod_mat(Z,p).transpose().rref()
    if k!=48:return None
    ids=[rows[next(j for j in range(len(X))if R[i,j])]for i in range(48)]
    return ids,det([X[i][:]for i in ids])

def jpoly(P):return [[int(i),int(j),str(c)]for (i,j),c in P.to_dict().items()]
def scipy(X):return None
def run(cap):
    H=list(load());V=[];tt=time.monotonic();domain={('F37',3):[T,2*S-1],('linear',3):[T,8*S-1,8*S+1]}
    for name,W in (H[4],H[3]):
        K=normalized(build(name,W));Z=dict(curve=name,modes=[])
        for a,b in ((0,1),(1,2),(0,2)):
            X=[[U[a][i]*U[b][j]for U in K]for i,j in product(range(16),repeat=2)]
            record=[];minors=[]
            for j in range(cap):
                res=minor(X,fmpq(0)if j%2==0 else fmpq(2,7),fmpq(1)if j%2==0 else fmpq(3,5),j+43813)
                assert res is not None
                R,D=res;E=D
                for factor in domain[name[:2]]:
                    while True:
                        A,B=divmod(E,factor)
                        if B:break
                        E=A
                E=E/E.leading_coefficient()
                record.append(dict(rows=R,det=jpoly(D),saturated=jpoly(E)));minors.append(E)
                print(name,(a,b),j,str(D.degrees()),str(E.degrees()),len(E),time.monotonic()-tt,flush=True)
                if E.total_degree()==0:break
            Q=None
            if len(minors)>1 and all(e.total_degree()>0 for e in minors):
                # If any two minors have no common root in t for every
                # regular s (constant resultant after pole removal), done.
                for i,j in [(0,j)for j in range(1,len(minors))]:
                    R=minors[i].resultant(minors[j],'t')
                    if not R:continue
                    G=fmpq_poly([R.to_dict().get((k,0),0)for k in range(R.degrees()[0]+1)])
                    Q=G if Q is None else Q.gcd(G)
                    if Q.degree()==0:break
            E0=dict(modes=(a,b),minors=record,resultant_s_gcd=None if Q is None else [str(q)for q in Q.coeffs()]);Z['modes'].append(E0)
            print('gcd s-only projected exceptional',name,(a,b),None if Q is None else str(Q.factor()),flush=True)
            out=V+[Z];Path(f'DPS48-SURFACE-PAIR-MINORS-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n')
        V.append(Z)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 8)
