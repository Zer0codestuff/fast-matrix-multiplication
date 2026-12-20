"""Balanced one-loop trace necklaces near DPS201 surface endpoints."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,combinations
from functools import lru_cache
from flint import fmpq,fmpq_poly
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_surface_puiseux_limits import build,valuations
from audit_DPS48_puiseux_invariant_boundary import vals,ties,finite
import json,time,sys

def tr2(A,B):
    U=defaultdict(fmpq_poly)
    for i,X in A.items():
        for j,Y in B.items():
            U[i+j]+=sum((X[4*r+s]*Y[4*s+r]for r,s in product(range(4),repeat=2)if X[4*r+s]and Y[4*s+r]),fmpq_poly())
    return {i:T for i,T in U.items()if T}
def mm(A,B,trans=False):
    U={}
    for i,X in A.items():
        for j,Y in B.items():
            W=U.setdefault(i+j,[fmpq_poly()for _ in range(16)])
            for r,s,t in product(range(4),repeat=3):
                x=X[4*r+s];y=Y[(4*t+s)if trans else (4*s+t)]
                if x and y:W[4*r+t]+=x*y
    return {i:T for i,T in U.items()if any(T)}
def prep(B):
    K=[]
    for T in B:
        Z=[];D=[]
        for W in T:
            V={}
            for x,Y in enumerate(W):
                for f,g,t in Y:
                    if f:
                        R=V.setdefault(t,[fmpq_poly()for _ in range(16)]);R[x]=f
            D.append(next(g for Y in W for f,g,t in Y if f));Z.append(V)
        K.append((D,Z))
    return K

def runs(H,need):
    @lru_cache(maxsize=9000)
    def word(t):
        a,b,c=[H[j][1][i]for i,j in enumerate(t)];return mm(mm(a,b),c,True)
    R=[]
    for i,j in product(range(48),repeat=2):
        if i>j or i not in need and j not in need:continue
        dd=prod([g for r in (i,j)for g in H[r][0]])
        for i0,j0 in product(range(2),repeat=2):
            x=(i,(i,j)[i0],(i,j)[j0]);y=(j,(j,i)[i0],(j,i)[j0]);W=tr2(word(x),word(y))
            if W:R.append(((i,j,i0,j0),{k:(V,dd)for k,V in W.items()}))
    return R
def prod(T):
    z=fmpq_poly([1])
    for t in T:z=z*t
    return z

def main():
    H=list(load());name,W=H[3];S=build(name,W);K=prep(S);R=[];tm=time.monotonic()
    for x in (None,fmpq(1,2)):
        V=valuations(S,x)
        need=set()
        for i,T in enumerate(V):
            if any(j<0 for U in T for V0 in U for j,c,k in V0):need.add(i)
        C=runs(K,need);P=vals(C,x);a,b=finite(P);D=ties(P)
        U=dict(curve=name,s=str(x),potential_pole_set=sorted(need),invariants_nonzero=len(C),generic_slopes=a,obstructions=b,ties=D,remaining_ties=[T for T in D if T['restriction']is None or len(T['restriction'])>1])
        print({k:v if k!='ties'else len(v)for k,v in U.items()},time.monotonic()-tm,flush=True)
        R.append(U);Path('DPS48-F37-PUISEUX-NECKLACE-BOUNDARY.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
