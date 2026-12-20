"""Near-saturated Koszul flattening: rank-one pair compatibility for crown4 rank11."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from collections import Counter,defaultdict
from flint import nmod_mat
import numpy as np
import sys,time,json
from audit_E35_nested_cross_koszul import coeff
def proj(n,p):
    return [((0,)*i+(1,)+V)for i in range(n)for V in product(range(p),repeat=n-i-1)]
def flat(p,seed):
    l=4;n,T=coeff(l,0);G=Random(seed);P=np.asarray([[G.randrange(p)for _ in range(n)]for j in range(5)],dtype=np.int64)
    A=list(combinations(range(5),2));B=list(combinations(range(5),3));J={v:i for i,v in enumerate(B)}
    E=np.zeros((5,len(B),len(A)),dtype=np.int64)
    for a in range(5):
        for j,V in enumerate(A):
            if a in V:continue
            R=tuple(sorted((a,*V)));E[a,J[R],j]=(-1)**R.index(a)
    F=np.zeros((70,70),dtype=np.int64)
    for i,j,k,w in T:
        X=np.einsum('a,auv->uv',P[:,i],E)
        F[k::n,j::n]=(F[k::n,j::n]+w*X)%p
    Q,r=nmod_mat(F.T.tolist(),p).nullspace()
    return n-r if False else r, np.asarray(Q.tolist(),dtype=np.int64)[:,:r].T,P,E
def run(p):
    tt=time.monotonic();L=[];lim=50
    for s in range(lim):
        r,K,P,E=flat(p,969528+s)
        if r==5:break
    print('p',p,'rank',70-r,'seed',969528+s,flush=True)
    if r!=5:return
    Y=K.reshape((5,10,7));A=np.asarray(proj(5,p),dtype=np.int64);Z=np.einsum('xa,auv->xuv',A,E,optimize=True)%p
    H=np.einsum('xuv,yui->xyvi',Z,Y,optimize=True)%p
    Aeq=proj(7,p);Q={};S=Counter();N=0;good=defaultdict(set);allc=set()
    for c in Aeq:
        W=(H@np.asarray(c,dtype=np.int64))%p
        flat0=W.reshape((len(A),50));nn=np.any(flat0,axis=1)
        ix=flat0.argmax(axis=1)//10
        # first nonzero position (argmax above only maximal residue;
        # use first nonzero bool location to recover row and column).
        pos=(flat0!=0).argmax(axis=1);row=pos//10;col=pos%10
        val0=flat0[np.arange(len(A)),pos]
        X=W[np.arange(len(A)),row,:];Y0=W[np.arange(len(A)),:,col]
        fail=np.any((W*val0[:,None,None]-Y0[:,:,None]*X[:,None,:])%p!=0,axis=(1,2))
        good0=np.flatnonzero(~fail);N+=len(good0)
        if len(good0):allc.add(tuple(c))
        for i in good0:
            if not nn[i]:q=(0,)*5
            else:
                z=Y0[i];a=int(next(v for v in z if v));q=tuple(map(int,z*pow(a,-1,p)%p))
            S[q]+=1;good[q].add(tuple(c))
            if q not in Q:Q[q]=[]
            if len(Q[q])<10:Q[q].append((tuple(map(int,A[i])),c))
    O=dict(p=p,seed=969528+s,flatten_rank=70-r,pairs=N,c_rays=len(allc),line_profiles=[dict(line=k,count=v,distinct_c=len(good[k]),c_span=nmod_mat(list(good[k]),p).rank(),first=Q[k])for k,v in S.most_common()])
    Path(f'B-E35-CROWN4-SLACK-ONE-PAIR-LOCUS-p{p}.json').write_text(json.dumps(O,indent=2)+'\n')
    print({k:v if k!='line_profiles'else len(v)for k,v in O.items()},'seconds',time.monotonic()-tt,flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 3)
