#!/usr/bin/env python3
"""Integer, bounded input-coordinate shears for exact linear circuit evaluation only."""
from pathlib import Path
import numpy as np
from linear import Tape,cse,multiply_tapes,reverse,validate,transpose_rows
from flat_baseline import read,check_whole
from hierarchical import data,choices,sparse,local_variants,cost
import sys,json,hashlib
def pre_tape(n,history):
    T=Tape(n);w=list(range(1,n+1))
    for i,j,k in history:w[i]=T.add(w[i],T.times(w[j],k))
    return T.prune(w)

def substitute(R,n,history):
    A=np.zeros((len(R),n),dtype=np.int64)
    for i,r in enumerate(R):
        for j,c in r.items():A[i,j]=c
    for i,j,k in history:A[:,j]-=k*A[:,i]
    return A

def greedy(R,n,L,pen,restrict):
    A=substitute(R,n,[])
    history=[]
    # Stable deterministic weight: a nonzero counts 1, plus pen times
    # (abs(c)>1) and pen/4 per additional binary magnitude.
    W=np.array([0]+[1+pen*(t>1)+pen/4*max(0,t.bit_length()-2) for t in range(129)])
    allowed=np.ones((n,n),dtype=bool)
    np.fill_diagonal(allowed,False)
    if restrict:
        coord=[(i//8,i%8) for i in range(n)]
        B=np.array([[(r//2,c//2)==(R//2,C//2) for (R,C) in coord]for (r,c) in coord],dtype=bool)
        allowed &= B
    for q in range(L):
        cur=W[np.abs(A)].sum(axis=0)
        best=(-1,None)
        for k in (-1,1,-2,2):
            new=np.abs(A[:,None,:]-k*A[:,:,None])
            val=np.where(allowed,np.sum(W[np.minimum(new,128)],axis=0)*(-1)+cur[None,:]-(abs(k)), -1e20)
            val[np.max(new,axis=0)>32]=-1e20
            i,j=np.unravel_index(val.argmax(),val.shape)
            if val[i,j]>best[0]:best=(float(val[i,j]),(int(i),int(j),k))
        if best[0]<=0:break
        i,j,k=best[1]
        A[:,j]-=k*A[:,i];history.append((i,j,k))
    return history

def decode_matrix(R,L,h):
    return [{i+L*j:v for i,v in row.items()} for j,(_,X) in enumerate(R) for row in sparse(X)]

def tform(M,hist):
    r=[]
    for row in M:
        a=list(row)
        for i,j,k in hist:a[j]-=k*a[i]
        r.append(a)
    return r

def rechoose(pre,dec,hist):
    pool=[local_variants(B,L) for B,L in zip(pre,dec)]
    choices=[]
    for opts in pool:
        a=min(opts,key=lambda z:sum(map(cost,tform(z[0],hist)))+sum(map(cost,z[1])))
        choices.append(a)
    return choices

def stage(orig,selected,hist,leg,orient=False):
    pre=[d for y,_ in selected for d in sparse(y)]
    Q=sparse(substitute(pre,64,hist).tolist())
    if not orient:
        mid=cse(Q,64,2,2,normalize=2)
    else:
        mid=reverse(cse(transpose_rows(Q,64),len(Q),2,2,normalize=2))
    t=multiply_tapes(pre_tape(64,hist),mid)
    validate(t,pre)
    local=[{4*i+j:c for j,c in row.items()}for i,(_,X) in enumerate(selected)for row in sparse(X)]
    d=cse(local,192,2,2,normalize=2)
    t=multiply_tapes(t,d)
    if leg==2:t=reverse(t)
    validate(t,orig if leg!=2 else transpose_rows(orig,64))
    return t, (len(hist),orient,len(mid['gates']),len(d['gates']))

def main():
    for s in map(int,sys.argv[1:] or [1047]):
        src,sha=read(s);pre,dec,osh=data(s)
        legs=list(map(list,zip(*src)))
        p=[];st=[]
        for a in range(3):
            start=choices(pre[a],dec[a],'min-local')
            source=[d for y,_ in start for d in sparse(y)]
            hist=[([],dict())]
            for pen in (0.25,1.0,2.0):
                for restrict in (True,False):
                    z=greedy(source,64,44,pen,restrict)
                    for k in sorted({min(16,len(z)),len(z)}):
                        if k:hist.append((z[:k],dict(penalty=pen,within_physical_block=restrict,max_operations=k)))
            R=[];best=None;info=None
            for z,G in hist:
                for choice in (0,1) if z else (0,):
                    X=rechoose(pre[a],dec[a],z) if choice else start
                    for tr in (False,True):
                        t,stats=stage(legs[a],X,z,a,tr)
                        k=dict(stats=stats,used_new_leaf_basis=bool(choice),**G)
                        if best is None or len(t['gates'])<len(best['gates']):best=t;info=k;print(s,a,len(t['gates']),k,flush=True)
                        R.append(dict(gates=len(t['gates']),parameters=k))
            p.append(best);st.append(info)
            f=Path(__file__).with_name(f'shear-{s}-leg{a}.json')
            f.write_text(json.dumps(R,separators=(',',':'))+'\n')
        check_whole(src,sha,*p,dict(method='48 literal outer maps + unimodular input line shears',perleg=st,outersha=osh),Path(__file__).with_name(f'shear-{s}-certified.json'))
if __name__=='__main__':main()
