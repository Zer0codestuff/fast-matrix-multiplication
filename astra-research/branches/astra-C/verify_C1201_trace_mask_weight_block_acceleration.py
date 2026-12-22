#!/usr/bin/env python3
"""Same C1200 Borel test, weight-block caching and optional full unipotent safeguards in small characteristic."""
import argparse,json
from pathlib import Path
from itertools import product
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C


def weights(M,B):
 ww={}
 for i,v in enumerate(B):
    z={M.weight(x) for x,j in zip(M.triples,v) if j}
    assert len(z)==1
    ww.setdefault(z.pop(),[]).append(i)
 return list(ww.values())

def rrefN(A,p):
 A=A%p;r=0
 for j in range(A.shape[1]):
    z=np.flatnonzero(A[r:,j]);
    if not len(z):continue
    i=r+int(z[0]);
    if i!=r:A[[i,r]]=A[[r,i]]
    k=pow(int(A[r,j]),-1,p);A[r,j:]=A[r,j:]*k%p;v=A[:,j,None].copy();v[r]=0;A[:,j:]=(A[:,j:]-v*A[r,j:])%p
    r+=1
    if r==A.shape[0]:break
 return A[:r]

def precalc(Z,AB,groups,p):
 ids=[];bases=[]
 for G in groups:
    seen={};idx=[];B=[]
    for X in Z:
        Y=X@AB[:,G]%p;Y=Y[(Y!=0).any(axis=1),:];R=rrefN(Y,p);z=tuple(map(tuple,R));
        if z not in seen:seen[z]=len(seen);B.append(R)
        idx.append(seen[z])
    ids.append(idx);bases.append(B)
 return np.array(ids,dtype=np.int64).T,bases

def recheck(M,F,LL,i,j,k):
 E=[LL[0][i],LL[1][j],LL[2][k]];B=M.startAB(E[0]['basis']);Z=M.cons(E[1]['basis'],0,2)+M.cons(E[2]['basis'],1,2)
 DC=[[F.r(sum(a*b for a,b in zip(x,v))) for v in B] for x in Z];D=F.null(DC,len(B));N=[np.array([F.r(sum(c*v[x] for c,v in zip(z,B))) for x in range(len(M.triples))],dtype=object).reshape(M.dims) for z in D]
 if len(N)<8:return dict(dim=len(N),exact_refinement='rank')
 native=[M.footprint(M.native,*s) for s in C.PAIRS]
 def bad(Q0):
    for ip,s in enumerate(C.PAIRS):
        for w,v in M.footprint(Q0,*s).items():
            lim=native[ip][w]+E[ip]['alloc'].get(w,0)
            if v>lim:return dict(pair=s,weight=w,footprint=v,allowed=lim)
    return None
 if len(N)==8:
    j0=bad(N)
    if j0 is not None:return dict(dim=8,exact_refinement='footprint',bad=j0)
 if len(N)==9:
    G=weights(M,[list(V.reshape(-1)) for V in N]);out=[]
    for J in G:out.append(bad([v for h,v in enumerate(N) if h not in J]))
    if all(v is not None for v in out):return dict(dim=9,exact_refinement='all_weight_hyperplanes',bad=out)
 return dict(dim=len(N),exact_refinement=None)

def test(p,neg):
 F=C.Field(p);M=C.Model(F,neg);q=p or 1009
 S=[M.envelopes(*s) for s in C.PAIRS]; LL=[s[0] for s in S];
 nums=[dict(alloc=x,relaxed=len(y),exact=sum(z['exact'] for z in y)) for y,x in S];print('p',p,'neg',neg,'envelopes',nums,flush=True)
 CM=[[np.array([[C.mod(x,q) for x in R] for R in M.cons(w['basis'],*s)],dtype=np.int64) for w in z] for s,z in zip(C.PAIRS[1:],LL[1:])];out=[];ref=[]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);BM=np.array([[C.mod(x,q) for x in R] for R in B],dtype=np.int64).T;I=weights(M,B);n=list(map(len,I));
    a,AX=precalc(CM[0],BM,I,q); b,BX=precalc(CM[1],BM,I,q)
    tab=[]
    for r in range(len(n)):
        tab.append([ [ n[r]-C.rank_mod(np.concatenate([P,Q],axis=0),q) for Q in BX[r]] for P in AX[r]])
    T=np.zeros((len(a),len(b)),dtype=np.int64)
    for r in range(len(n)):
        K=np.array(tab[r],dtype=np.int64);T+=K[a[:,r,None],b[None,:,r]]
    for j,k in np.argwhere(T>=8):
        z=recheck(M,F,LL,i,j,k);o=dict(i=i,j=int(j),k=int(k),**z);(ref if z['exact_refinement'] else out).append(o)
    print('AB',i,'max',int(T.max()),'survivors',len(out),'exact refinements',len(ref),flush=True)
 return dict(characteristic=p,negative_control=neg,envelopes=nums,residual=out,exact_refinements=ref)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=0);pa.add_argument('--negative',action='store_true'); a=pa.parse_args()
 Z=test(a.p,a.negative);print('DONE',a.p,len(Z['residual']),len(Z['exact_refinements']),flush=True)
 Path(f'C-FMM-1201-TRACE-MASK-BORDER8-CHAR{a.p}'+('-CONTROL' if a.negative else '')+'.json').write_text(json.dumps(Z,indent=2)+'\n')
