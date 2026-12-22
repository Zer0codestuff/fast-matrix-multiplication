#!/usr/bin/env python3
"""Numerical only. Cross product phi br<=13 plus the explicit 9-slot real CW scalar sector would give O br<=22."""
from itertools import product
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1167_octonion_torus_signatures import basis
from scout_C1172_triality_22_with_fixed_and_polar import Z
from verify_C1157_octonion_rational_23_self_contained import target,P,SIG

def phi():
 T=np.array([target(i,j,k) if min(i,j,k)>0 else 0 for i,j,k in product(range(8),repeat=3)]).reshape(8,8,8)
 W=np.zeros((8,8),int)
 for i,p in enumerate(P):W[p,i]=SIG[i]
 Y=basis(1)@W
 out=np.einsum('pi,qj,rk,ijk->pqr',Y,Y,Y,T,optimize=False)
 s=T.copy(); assert np.array_equal(s,-s.transpose(1,0,2)); assert np.array_equal(s,-s.transpose(0,2,1))
 return out/4

def generate(p,u,v):
 ww=np.array([0,0,u,-u,v,-v,u+v,-(u+v)])%p
 t=phi(); Q=np.array([s for s in product(range(8),repeat=3) if s<tuple(k^1 for k in s) and sum(ww[k] for k in s)%p==0]);
 for s in product(range(8),repeat=3):assert not t[s] or sum(ww[k] for k in s)%p==0,(p,u,v,s,t[s]);
 G=t[tuple(Q.T)]; return ww,Q,[Z[Q[:,i],:] for i in range(3)],G

def wrap(W,env,n,nt,jac=True):
    ww,uu,sel,targ,ff=env
    x=W.reshape(-1,3,8).copy(); x[n:]*=ff; x[:,:,0]=0
    z=x@Z.T
    y=z[:,np.arange(3)[None,:],uu].transpose(0,2,1)
    a,b,c=y.transpose(1,0,2);se=sel
    out=np.zeros(len(targ),complex);blocks=[]
    def ori(a,b,c,mask=None):
        nonlocal out
        out+=a*b*c
        if jac:
            z=[b[:,None]*c[:,None]*se[0], a[:,None]*c[:,None]*se[1], a[:,None]*b[:,None]*se[2]]
            for i in range(3):z[i][:,0]=0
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
    R=np.concatenate([out.real-targ.real,out.imag-targ.imag]);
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
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=5);a=pa.parse_args()
 out=[]; rng=np.random.default_rng(1180);best=10
 for p,u,v,n,m in ((3,1,1,4,1),(3,1,2,4,1),(2,1,1,6,1),(5,1,1,2,3)):
    ww,q,sel,T=generate(p,u,v);ff=np.array([ww]*3)==0; env=ww,q,sel,T,ff
    for nt in range(min(3,n//2)+1):
        for i in range(a.loops):
            W=rng.normal(0,.35,size=24*(n+m));Y,err,steps=fit(W,env,n,nt,400)
            out.append(dict(p=p,u=u,v=v,num_orbit=n,num_fixed=m,trial=i,num_tangent=nt,residual=err,accepted=steps,largest=float(np.max(abs(Y)))))
            if err<best:
                best=err;np.savez('C-FMM-1180-WIP-BESTPHI13.npz',params=Y,p=p,n=n,m=m,ww=ww,tangent=nt,residual=err)
            if i==0 or i==a.loops-1:print(out[-1],flush=True)
            if err<1e-10: print('EXACTIFICATION_CANDIDATE',flush=True);break
        Path('C-FMM-1180-WIP-ALTERNATING-OCTONION-PHI13.json').write_text(json.dumps(out,indent=2)+'\n')
        if err<1e-10:break
    if err<1e-10:break
