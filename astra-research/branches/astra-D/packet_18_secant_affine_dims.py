"""Refine each visible secant via its affine interior completion space over F3."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
import numpy as np
from packet_18_visible_secant_floor import A,projective,echelon

def mat(V):return np.asarray(V,dtype=np.int64)%3

def reduce_visible(M, E, b, c):
    n,m=M.shape
    # Row-Schur elimination by bottom rows: use right columns first,
    # then any remaining bottom-row dimension has right projection zero.
    W=np.array([M,*E],dtype=np.int64)%3
    pc=[];i=b;rc=list(range(c,m))+list(range(c))
    for j in rc:
        hit=np.flatnonzero(W[0,i:,j])
        if not len(hit):continue
        k=i+int(hit[0]);W[:,[i,k]]=W[:,[k,i]]
        W[:,i]*=int(W[0,i,j]);W[:,i]%=3
        assert not W[1:,i].any()
        v=W[:,:,j].copy();v[:,i]=0
        W=(W-v[:,:,None]*W[:,i:i+1,:])%3
        i+=1;pc.append(j)
    # Right-column projection of surviving top rows. These columns have
    # no dependence on the top-left affine parameters.
    jj=[j for j in range(m) if j not in pc]
    W=W[:,:b,jj];kr=0;ec=0
    for j,j0 in enumerate(jj):
        if j0<c:continue
        assert not W[1:,:,j].any()
        hit=np.flatnonzero(W[0,kr:,j])
        if not len(hit):continue
        k=kr+int(hit[0]);W[:,[kr,k]]=W[:,[k,kr]]
        W[:,kr]*=int(W[0,kr,j]);W[:,kr]%=3
        v=W[:,:,j].copy();v[:,kr]=0
        W=(W-v[:,:,None]*W[:,kr:kr+1,:])%3
        kr+=1;ec+=1
    jc=[j for j,j0 in enumerate(jj) if j0<c]
    T=W[:,kr:,jc]
    assert (i-b+ec)==len(echelon(M[b:,:]))+len(echelon(M[:,c:]))-len(echelon(M[b:,c:]))
    return i-b+ec,T

def possible(N,g):
    r,c=N.shape[1:]
    v=N[0].ravel()
    E=A.P.basis([a.ravel() for a in N[1:]])
    vv=A.P.quotient(v,E)
    if not any(vv):return True
    if g==0:return False
    if len(echelon(N[0]))<=g:return True
    # For rank<=1: any proportional class of a primitive matrix.
    # Enumerate small affine fibers; contraction to the smaller side if cheaper.
    if len(E)<=8:
        rows=mat(list(E.values()))
        for t in product(range(3),repeat=len(rows)):
            x=(v+mat(t)@rows).reshape(r,c)%3
            if len(echelon(x))<=g:return True
        return False
    if g==1 and r+c<=12:
        for aa,bb in product(projective(r),projective(c)):
            x=A.P.quotient(np.outer(aa,bb).ravel(),E)
            if x==vv or all((a+b)%3==0 for a,b in zip(x,vv)):return True
        return False
    return None

def exact_screen(H,envelopes,C):
    out=[]
    for ax in range(3):
        q,p=(ax+1)%3,(ax+2)%3
        F0=np.moveaxis(H,ax,0)[A.P.ds[ax]:]
        if (q,p)!=tuple(sorted((q,p))):F0=F0.transpose(0,2,1)
        n,m=F0.shape[1:];b,c=A.P.ds[q],A.P.ds[p]
        def exp(v):
            x=np.zeros((n,m),dtype=np.int64)
            x[:b,:c]=np.asarray(v).reshape(b,c)
            return x
        E=[exp(x) for x in envelopes[ax].values()]
        M=A.P.basis([x.ravel() for x in E])
        D=echelon([A.P.quotient(f.ravel(),M) for f in F0]);r=len(D)
        if r<C-1:continue # codim <=1
        g=1 if r==C else 2
        hist=Counter();L=[];low=[];vr=[]
        for t in projective(r):
            new=(mat(t)@mat(D)%3).reshape(n,m)
            v,N=reduce_visible(new,E,b,c)
            ok=(v<=g and possible(N,g-v))
            hist[f'{v},{ok}']+=1
            if v<2 and ok is not False:low.append(t)
            if v==2 and ok is not False:vr.append(len(M)-len(A.P.basis([a.ravel() for a in N[1:]])))
            if ok is not False:L.append(t)
        z=len(echelon(L))
        out.append(dict(axis=ax,quotient_rank=r,span_generated_by_rank_at_most=g,exact_or_undecided_rank_span=z,hist=hist,
            low_rank_span=len(echelon(low)), completion_affine_dims=Counter(vr), excludes=z<r))
    return out


if __name__=='__main__':
    for old in (5,6):
        E=json.load(open(f'packet_18_multi_old_helper_screen_{old}_result.json'))['rows']
        H0=next(r for r in E if r['not_excluded'])
        i=H0['extension'];k,L=list(A.D.GG.items())[i]
        R=A.D.test(i,k,[*A.D.L0.values(),*L],include_rows=True)
        for q in H0['not_excluded']:
            _,H=A.updated(q['helpers'])
            print(old,exact_screen(H,R['envelope_rows'],old+1),flush=True)
