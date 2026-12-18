#!/usr/bin/env python3
'''Four projective coordinate ratios, rationalizing all known coordinate axes.'''
from pathlib import Path
from itertools import product
import sys,json,time,numpy as np
from fractions import Fraction as F
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_formal_curves import PRIMES,crt
from residual_public_rank16_multichart import indices

def main(n,o,pc):
    W,C,K=chart(n);fc=lambda i:(i//24,(i%24)//8,i%8);flat=[x for t in W for f in t for x in f]
    coords=[(280,287),(240,243),(77,72),(52,48)];der=list(map(F,['1','1/4','2','1/2']))
    if n!='4x4x4_48_201':raise ValueError(n)
    center=[flat[i]/flat[j] for i,j in coords];indices0={q:j for j,q in enumerate(K)}
    B=[[F(0)]*352 for i in range(4)]
    for i,(a,b) in enumerate(coords):
        if fc(a) in indices0:B[i][indices0[fc(a)]]+=1
        if fc(b) in indices0:B[i][indices0[fc(b)]]-=center[i]
    S=indices(o);I={k:i for i,k in enumerate(S)};ss=[];pp=[];tic=time.monotonic()
    splits={}
    for i,k in enumerate(S[1:],1):splits[i]=[(I[j],I[tuple(x-y for x,y in zip(k,j))]) for j in product(*(range(v+1) for v in k)) if any(j) and j!=k]
    for p in PRIMES[:pc]:
        J0=np.array([[mod(x,p) for x in c] for c in C],dtype=np.int64).T.copy()
        J=np.vstack([J0,np.array([[mod(x,p) for x in row] for row in B],dtype=np.int64)]);R=np.eye(516,dtype=np.int64)
        q,U,rows=eliminate(J,p,R)
        if q!=352:print('skip prime',p,q,flush=True);continue
        pp.append(p)
        V=np.zeros((len(S),16,3,8),dtype=np.int64);V[0]=np.array([[[mod(x,p) for x in t] for t in z] for z in W],dtype=np.int64)
        AB=np.zeros((len(S),16,8,8),dtype=np.int64);AB[0]=V[0,:,0,:,None]*V[0,:,1,None,:]%p
        d0=[mod(x,p) for x in der]
        for i,k in enumerate(S[1:],1):
            bx=np.zeros((16,8,8),dtype=np.int64);rhs=np.zeros((8,8,8),dtype=np.int64)
            for j,l in splits[i]:
                bx=(bx+(V[j,:,0,:,None]*V[l,:,1,None,:]))%p
                rhs=(rhs+np.sum((AB[j,:,:,:,None]*V[l,:,2,None,None,:])%p,axis=0))%p
            rhs=(rhs+np.sum((bx[:,:,:,None]*V[0,:,2,None,None,:])%p,axis=0)).reshape(512)%p
            b0=np.zeros(4,dtype=np.int64)
            for j,w in enumerate(k):
                if w:
                    r=list(k);r[j]-=1;b0[j]=d0[j]*V[(I[tuple(r)],*fc(coords[j][1]))]%p
            Z=(R@np.concatenate([-rhs,b0]))%p
            if np.any(Z[q:]):print('MODULAR MULTIVARIATE OBSTRUCTION',p,k,flush=True);return
            for x,(h,m,j) in zip(Z,K):V[i,h,m,j]=x
            AB[i]=(bx+V[i,:,0,:,None]*V[0,:,1,None,:]+V[0,:,0,:,None]*V[i,:,1,None,:])%p
        ss.append(V.reshape(len(S),384));print('prime',p,'order',o,'coefficients',len(S),'elapsed',round(time.monotonic()-tic,1),flush=True)
    assert len(pp)>=2
    HH=[]
    for k,i in enumerate(S):
        V=[crt([z[k,j] for z in ss],pp) for j in range(384)]
        HH.append(list(map(str,V)))
    print('reconstructed exact multi-series coefficients',len(HH),'coordinates',384,'elapsed',round(time.monotonic()-tic,1),flush=True)
    (D/(n+'_public_rank16_natural_multichart_'+str(o)+'.json')).write_text(json.dumps({'order':o,'indices':S,'projective_coordinates':coords,'scale':list(map(str,der)),'center':list(map(str,center)),'primes':pp,'series':HH},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 6,int(sys.argv[3]) if len(sys.argv)>3 else 6)
