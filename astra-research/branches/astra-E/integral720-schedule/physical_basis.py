#!/usr/bin/env python3
"""Global integral preconditioning with shared block shears, then split shears."""
from build import *
from structure import forest,logical_cache
from laurent import pack
import argparse

def shape_index(r,q):
    return np.array([[(r*i+u)*4*q+q*j+v for u,v in itertools.product(range(r),range(q))]for i,j in itertools.product(range(4),repeat=2)],dtype='int64')

def cond(Q,r,q,pen,limit,mode,seed=0):
    A=Q.copy();n=A.shape[1]; ix=shape_index(r,q);k=r*q
    hist=[]
    optsT=[-1,1,-2,2]
    for j in range(limit):
        C=fweight(A[:,ix],pen).sum(axis=0)
        best=(-1,None)
        for t in optsT:
            Z=A[:,ix][:,:,:,None]*t-A[:,ix][:,:,None,:]
            val=C[:,None,:]-fweight(Z,pen).sum(axis=0)
            val[np.max(np.abs(Z),axis=0)>24]=-1e8
            for b in range(16):np.fill_diagonal(val[b],-1e8)
            if mode!='split' and j<12:
                X=val.sum(axis=0)-16*abs(t)
                i,h=np.unravel_index(X.argmax(),X.shape)
                if X[i,h]>best[0]:best=(float(X[i,h]),[(int(ix[b,i]),int(ix[b,h]),t)for b in range(16)])
            if mode!='together':
                val-=abs(t)
                b,i,h=np.unravel_index(val.argmax(),val.shape)
                if val[b,i,h]>best[0]:best=(float(val[b,i,h]),[(int(ix[b,i]),int(ix[b,h]),t)])
        if best[0]<=0:break
        for i,k,t in best[1]:
            A[:,k]-=t*A[:,i];hist.append((i,k,t))
    assert np.max(np.abs(A))<4000
    return A,hist

def physical_tape(n,hist):
    T=Tape(n);y=list(range(1,n+1))
    for i,j,c in hist:y[i]=T.add(y[i],T.times(y[j],c))
    return T.prune(y)

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--leg',type=int,default=-1);opts=arg.parse_args()
    A=load(720)
    P0=local_source_720();factor_validate(P0,A)
    out={}
    for i,(V,n,(r,q)) in enumerate(zip(A,SIZE,BLOCKS)):
        if opts.leg not in (-1,i):continue
        C=rows(V);want=transpose_rows(C,n)if i==2 else C
        cands=[]
        def add(T,msg,rev=False):
            if i==2 and rev:T=reverse(T)
            validate(T,want);cands.append((len(T['gates']),T,msg));print(i,len(T['gates']),msg,flush=True)
        for tag in ('local-bases','structural','laurent'):
            f=HERE/f'{tag}-720.json'
            if f.exists():add(json.loads(f.read_text())['stages'][i],[tag])
        current=json.loads((HERE/f'laurent-720-leg{i}.json').read_text())if(HERE/f'laurent-720-leg{i}.json').exists()else None
        if current:add(current,['laurent-leg'])
        for k,variant in [('zero',None),('zero',(1,2,1)),('cleared',None),('cleared',(1,3,2))]:
            E=pack(P0[i],i,k,variant)
            X=np.concatenate([W for W,Q in E],axis=0)
            _,Y=prepare(E);Y=cse(Y,len(X),2,2,normalize=2)
            for mode in ('split','mixed'):
                for pen in (0.5,1.5):
                    Q,h=cond(X,r,q,pen,60,mode)
                    R=transpose_rows(rows(Q),n)
                    U=physical_tape(n,h)
                    for tag in ('cse','forest'):
                        Z=reverse(cse(R,len(X),2,2,normalize=2) if tag=='cse' else forest(R,len(X)))
                        V=multiply_tapes(multiply_tapes(U,Z),Y)
                        add(V,['physical shear',k,variant,tag,mode,pen,len(h)],True)
        z,c=logical_cache(720,i,cands,{},'physical');out[i]=z
    if len(out)==3:save(720,[out[i] for i in range(3)],dict(name='physical'))
if __name__=='__main__':main()
