"""Find (or count) exact residual splittings into six Segre atoms plus one Segre tangent."""
from pathlib import Path
from collections import Counter
import json
from itertools import product
from fractions import Fraction as Q
import contextlib,io
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
 import packet_18_dual_envelope as D
from packet_six_hensel import coordinates as cin

P=D.P
def mat(V):return np.asarray(V,dtype=np.int64)%3

def tangent(a,c):
    return [*(np.outer(c,y).ravel() for y in np.eye(len(a),dtype=np.int64)),
            *(np.outer(z,a).ravel() for z in np.eye(len(c),dtype=np.int64))]

def subsolve(A,B):
    return mat(cin(tuple(map(int,A)),[tuple(map(int,x)) for x in B]))

def attempt(n,L,X):
    L1=[*D.L0.values(),*L]
    K=P.basis([t for t,*_ in L1])
    rank=len(K)
    assert rank in (7,8)
    if rank==8:return rank,[],[]
    accept=[];witnesses=[]
    for p,a,c in L:
        T=tangent(a,c)
        V=[P.quotient(t,K) for t in T]
        Pi=P.basis(V)
        F=[P.quotient(t,K) for t in D.B]
        if any(any(P.quotient(x,Pi)) for x in F):continue
        accept.append(p)
        if len(accept)>1:continue
        assert len(P.basis(F))==1
        e=next(x for x in F if any(x))
        pp=next(i for i,v in enumerate(e) if v)
        b=tuple(int(x[pp]*e[pp]%3) for x in F)
        assert any(b)
        K2=P.basis([*K.values(),*T]);assert len(K2)>7
        TL=[];VL=[]
        for t,x in zip(T,V):
            if len(P.basis([*VL,x]))>len(VL):TL.append(t);VL.append(x)
        cp=subsolve(e,VL)
        tau=cp@mat(TL)%3
        assert tuple(P.quotient(tau,K))==tuple(e)
        U=[p];US=[(a,c)]
        for t,a0,c0 in L1:
            if len(P.basis([*U,t]))>len(U):U.append(t);US.append((a0,c0))
        assert len(U)==7 and len(US)==7
        MM=(mat(D.B)-mat(b)[:,None]*tau[None,:])%3
        AA=mat([subsolve(z,U) for z in MM])
        rs=mat(b)[:,None]*tau[None,:]+AA@mat(U)
        assert np.array_equal(mat(rs),mat(D.B)) and all((AA[:,k]!=0).any() for k in range(1,7))
        witnesses.append(dict(extension=n,base_A=list(a),base_B=list(b),base_C=list(c),tau=tau.reshape(len(c),len(a)).tolist(),
            base_correction_B=AA[:,0].tolist(),
            simple_atoms=[(list(a0),AA[:,i].tolist(),list(c0)) for i,(a0,c0) in enumerate(US) if i]))
    return rank,accept,witnesses

if __name__=='__main__':
    hist=Counter();out=[];w=[]
    for i,(q,L) in enumerate(D.GG.items()):
        r,A,V=attempt(i,L,q)
        hist[(r,bool(A))]+=1
        if A:
            out.append(dict(extension=i,num_base_pairs=len(A),vectors=[list(p) for p in A]))
            if len(w)<40:w.extend(V)
    obj=dict(sha=P.h,counts={str(k):v for k,v in hist.items()},surviving_pair_atoms=sum(t['num_base_pairs'] for t in out),
             rank7_extensions=out,verified_residue_witnesses=w)
    Path('packet_18_two_high_scout_result.json').write_text(json.dumps(obj,indent=2,default=lambda u:int(u))+'\n')
    print({k:v for k,v in obj.items() if k not in ('rank7_extensions','verified_residue_witnesses')},len(w),flush=True)
