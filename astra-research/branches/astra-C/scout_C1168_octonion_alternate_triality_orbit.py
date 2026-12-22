#!/usr/bin/env python3
"""Numerical only: real trace/conjugate Fourier constraints for alternate triality torus axes."""
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
from scout_C1167_octonion_torus_signatures import split,signatures

Z=np.zeros((8,8),complex)
for i in range(0,8,2):
    Z[i,i]=1;Z[i,i+1]=1j;Z[i+1,i]=1;Z[i+1,i+1]=-1j

def geom(T,ww,p):
    I=np.array([q for q in product(range(8),repeat=3) if sum(ww[i][q[i]] for i in range(3))%p==0])
    q=I[np.array([tuple(x)<tuple(x^1) for x in I])]
    assert len(I)==2*len(q)
    ii, jj, kk = q.T
    assert np.all(T[ii,jj,kk].imag==0)
    return q, T[ii,jj,kk].real/4

def wrap(W,env,tangent,jac=True):
    uu,sel,targ=env
    x = W.reshape(-1,3,8)
    z=x@Z.T
    y=z[:,np.arange(3)[None,:],uu].transpose(0,2,1)
    a,b,c=y.transpose(1,0,2)
    # selectors are independently complex-evaluable real coordinate parameters.
    se=sel
    out=np.zeros(len(targ),complex);blocks=[]
    def p3(v):return np.prod(v,axis=0)
    def ori(a,b,c):
        nonlocal out
        out+=a*b*c
        if jac:return [b[:,None]*c[:,None]*se[0], a[:,None]*c[:,None]*se[1], a[:,None]*b[:,None]*se[2]]
    ii=0
    if tangent:
        u,v,w=a[0],b[0],c[0];r,s,t=a[1],b[1],c[1]
        block1=ori(r,v,w);block2=ori(u,s,w);block3=ori(u,v,t)
        ii=2
        if jac:
            blocks.extend([block2[0]+block3[0],block1[1]+block3[1],block1[2]+block2[2],block1[0],block2[1],block3[2]])
    for i in range(ii,a.shape[0]):
        rr=ori(a[i],b[i],c[i]);
        if jac:blocks.extend(rr)
    R=np.concatenate([out.real-targ,out.imag]);
    if not jac:return R
    J=np.concatenate(blocks,axis=1);return R,np.concatenate([J.real,J.imag],axis=0)

def fit(X,env,tangent,n=300):
    r,J=wrap(X,env,tangent);err=np.linalg.norm(r);G=J@J.T;Id=np.eye(len(r));lam=max(1e-8,err*.04);a=0
    for k in range(n):
        u=J.T@np.linalg.solve(G+lam*Id,-r);Y=X+u
        nex=wrap(Y,env,tangent,jac=False);e=np.linalg.norm(nex)
        if e<err and np.max(np.abs(Y))<1e4:
            X=Y;err=e;a+=1;lam=max(1e-14,lam*.62)
            if err<1e-10:break
            r,J=wrap(X,env,tangent);G=J@J.T
        else:lam*=3.2
    return X,float(err),a

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--loops',type=int,default=10);a=p.parse_args()
 X,base,nz,mat=split();out=[]; rng=np.random.default_rng(1168);best=10
 for p,n,k,allow in ((11,2,2,1),(7,3,3,1),(5,4,4,1),(3,7,7,0)):
    _,sig=signatures(p,mat);keys=sorted(sig)[:4]
    for j,key in enumerate(keys):
        ww=sig[key];q,T=geom(X,ww,p);env=q,[Z[q[:,i],:] for i in range(3)],T
        for tan in range(allow+1):
            for i in range(a.loops):
                W=rng.normal(0,.35,size=24*n)
                Y,err,steps=fit(W,env,tan,380)
                out.append(dict(p=p,num_orbit=n,j=j,key=key,trial=i,tangent=tan,residual=err,accepted=steps,largest=float(np.max(abs(Y)))))
                if err<best:
                    best=err;np.savez('C-FMM-1168-WIP-BEST22.npz',params=Y,p=p,n=n,ww=ww,tangent=tan,residual=err)
                if i==0 or i==a.loops-1:print(out[-1],flush=True)
                if err<1e-10: print('EXACTIFICATION_CANDIDATE',flush=True);break
            Path('C-FMM-1168-WIP-ALTERNATE-TORUS.json').write_text(json.dumps(out,indent=2)+'\n')
            if err<1e-10:break
        if err<1e-10:break
    if err<1e-10:break
