#!/usr/bin/env python3
'''Four natural affine coordinates of the public rational rank16 chart, with exact truncated multi-series.'''
from pathlib import Path
from itertools import product
import numpy as np
import sys,json,time
from fractions import Fraction as F
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_formal_curves import PRIMES,crt

def indices(o):return sorted((x for x in product(range(o+1),repeat=4) if sum(x)<=o),key=lambda x:(sum(x),x))

def main(n,o,pc):
    W,C,K=chart(n);x=[(i//24,(i%24)//8,i%8) for i in (26,4,1,52)];fs=[K.index(v) for v in x]
    scale=[F(-2),F(-1),F(2),F(1,2)];S=indices(o);I={k:i for i,k in enumerate(S)};ss=[];pp=[];tic=time.monotonic()
    r0=[i for i in range(len(K)) if i not in fs];perm=r0+fs;inv={j:i for i,j in enumerate(perm)}
    splits={}
    for i,k in enumerate(S[1:],1):
        splits[i]=[(I[j],I[tuple(x-y for x,y in zip(k,j))]) for j in product(*(range(v+1) for v in k)) if any(j) and j!=k]
    for p in PRIMES[:pc]:
        J0=np.array([[mod(x,p) for x in C[i]] for i in perm],dtype=np.int64).T.copy();J=J0.copy();R=np.eye(512,dtype=np.int64)
        q,U,rows=eliminate(J,p,R)
        if q!=348 or U!=list(range(348)):print('skip prime',p,q,U[-5:],flush=True);continue
        pp.append(p)
        V=np.zeros((len(S),16,3,8),dtype=np.int64);V[0]=np.array([[[mod(x,p) for x in t] for t in z] for z in W],dtype=np.int64)
        AB=np.zeros((len(S),16,8,8),dtype=np.int64);AB[0]=V[0,:,0,:,None]*V[0,:,1,None,:]%p
        for i,k in enumerate(S[1:],1):
            bx=np.zeros((16,8,8),dtype=np.int64);rhs=np.zeros((8,8,8),dtype=np.int64)
            for j,l in splits[i]:
                bx=(bx+(V[j,:,0,:,None]*V[l,:,1,None,:]))%p
                rhs=(rhs+np.sum((AB[j,:,:,:,None]*V[l,:,2,None,None,:])%p,axis=0))%p
            rhs=(rhs+np.sum((bx[:,:,:,None]*V[0,:,2,None,None,:])%p,axis=0)).reshape(512)%p
            Z=np.zeros(352,dtype=np.int64)
            if sum(k)==1:
                for j,v in enumerate(k):
                    if v:Z[inv[fs[j]]]=mod(scale[j],p)
            rhs=(R@((-rhs-J0@Z)%p))%p
            if np.any(rhs[q:]):
                print('MODULAR MULTIVARIATE OBSTRUCTION',p,k,flush=True);return
            Z[:q]=rhs[:q]
            for j,(term,m,x0) in zip(Z,(K[i0] for i0 in perm)):V[i,term,m,x0]=j
            AB[i]=(bx+V[i,:,0,:,None]*V[0,:,1,None,:]+V[0,:,0,:,None]*V[i,:,1,None,:])%p
        ss.append(V.reshape(len(S),384));print('prime',p,'order',o,'coefficients',len(S),'elapsed',round(time.monotonic()-tic,1),flush=True)
    assert len(pp)>=2
    HH=[]
    for k,i in enumerate(S):
        V=[crt([z[k,j] for z in ss],pp) for j in range(384)]
        HH.append(list(map(str,V)))
    print('reconstructed exact multi-series coefficients',len(HH),'coordinates',384,'elapsed',round(time.monotonic()-tic,1),flush=True)
    (D/(n+'_public_rank16_multichart_'+str(o)+'.json')).write_text(json.dumps({'order':o,'indices':S,'free_coordinates':x,'flat_coordinate_index':[26,4,1,52],'scale':list(map(str,scale)),'primes':pp,'series':HH},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 5,int(sys.argv[3]) if len(sys.argv)>3 else 5)
