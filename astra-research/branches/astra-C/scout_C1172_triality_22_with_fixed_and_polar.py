#!/usr/bin/env python3
"""Numerical only: cyclic order 3/5/7 with all admissible fixed gates in a 22-slot budget."""
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
from scout_C1167_octonion_torus_signatures import split,signatures
from scout_C1168_octonion_alternate_triality_orbit import Z,geom

def wrap(W,env,n,nt,jac=True):
    uu,sel,targ,ff=env
    x=W.reshape(-1,3,8).copy(); x[n:]*=ff
    z=x@Z.T
    y=z[:,np.arange(3)[None,:],uu].transpose(0,2,1)
    a,b,c=y.transpose(1,0,2)
    se=sel
    out=np.zeros(len(targ),complex);blocks=[]
    def ori(a,b,c,mask=None):
        nonlocal out
        out+=a*b*c
        if jac:
            z=[b[:,None]*c[:,None]*se[0], a[:,None]*c[:,None]*se[1], a[:,None]*b[:,None]*se[2]]
            if mask is not None:z=[x*mask[i] for i,x in enumerate(z)]
            return z
    for k in range(nt):
        i=2*k
        u,v,w=a[i],b[i],c[i];r,s,t=a[i+1],b[i+1],c[i+1]
        block1=ori(r,v,w);block2=ori(u,s,w);block3=ori(u,v,t)
        if jac:blocks.extend([block2[0]+block3[0],block1[1]+block3[1],block1[2]+block2[2],block1[0],block2[1],block3[2]])
    for i in range(2*nt,a.shape[0]):
        rr=ori(a[i],b[i],c[i],ff if i>=n else None)
        if jac:blocks.extend(rr)
    R=np.concatenate([out.real-targ,out.imag]);
    if not jac:return R
    J=np.concatenate(blocks,axis=1);return R,np.concatenate([J.real,J.imag],axis=0)

def fit(X,env,n,nt,steps=400):
    r,J=wrap(X,env,n,nt);err=np.linalg.norm(r);G=J@J.T;Id=np.eye(len(r));lam=max(1e-8,err*.04);a=0
    for k in range(steps):
        u=J.T@np.linalg.solve(G+lam*Id,-r);Y=X+u
        nex=wrap(Y,env,n,nt,jac=False);e=np.linalg.norm(nex)
        if e<err and np.max(np.abs(Y))<300:
            X=Y;err=e;a+=1;lam=max(1e-14,lam*.62)
            if err<1e-10:break
            r,J=wrap(X,env,n,nt);G=J@J.T
        else:lam*=3.2
    return X,float(err),a

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=10);a=pa.parse_args()
 X,base,nz,mat=split();out=[]; rng=np.random.default_rng(1172);best=10
 for p,n,m in ((3,7,1),(5,4,2),(7,3,1)):
    _,sig=signatures(p,mat);keys=[k for k in sorted(sig) if min(k[1])>0][:3]
    for j,key in enumerate(keys):
        ww=sig[key];q,T=geom(X,ww,p);ff=np.array(ww)==0; env=q,[Z[q[:,i],:] for i in range(3)],T,ff
        for nt in range(min(3,n//2)+1):
            for i in range(a.loops):
                W=rng.normal(0,.35,size=24*(n+m))
                Y,err,steps=fit(W,env,n,nt,460)
                out.append(dict(p=p,num_orbit=n,num_fixed=m,j=j,key=key,trial=i,num_tangent=nt,residual=err,accepted=steps,largest=float(np.max(abs(Y)))))
                if err<best:
                    best=err;np.savez('C-FMM-1172-WIP-BEST22.npz',params=Y,p=p,n=n,m=m,ww=ww,tangent=nt,residual=err)
                if i==0 or i==a.loops-1:print(out[-1],flush=True)
                if err<1e-10: print('EXACTIFICATION_CANDIDATE',flush=True);break
            Path('C-FMM-1172-WIP-ALTERNATE-TORUS-WITH-FIXED.json').write_text(json.dumps(out,indent=2)+'\n')
            if err<1e-10:break
        if err<1e-10:break
    if err<1e-10:break
