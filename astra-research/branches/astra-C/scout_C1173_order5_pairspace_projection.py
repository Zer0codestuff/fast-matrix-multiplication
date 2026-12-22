#!/usr/bin/env python3
"""Numerical only: eliminate A exactly in each least squares step, constrain real seed B,C scales."""
import argparse,json,time
from pathlib import Path
import numpy as np
from scout_C1167_octonion_torus_signatures import split,signatures
from scout_C1172_triality_22_with_fixed_and_polar import geom,Z,wrap

def init():
 T,_,_,mat=split();_,sig=signatures(5,mat); key=next(k for k in sorted(sig) if min(k[1])>0)
 ww=sig[key];q,targ=geom(T,ww,5);w=np.array(ww);return ww,q,targ,[Z[q[:,i],:] for i in range(3)],w==0

def coefs(BC,env,n,m,reg):
 ww,q,targ,sel,bfix=env;u=BC.copy();u[n:]*=bfix[1:,:]; z=u@Z.T
 B=z[:,0,q[:,1]].T;C=z[:,1,q[:,2]].T;
 AA=(B*C)[:,:,None]*sel[0][:,None,:];AA[:,n:,:]*=bfix[0,:];AA=AA.reshape(len(targ),-1)
 M=np.concatenate([AA.real,AA.imag],axis=0); tgt=np.concatenate([targ,np.zeros_like(targ)]);
 e,s,v=np.linalg.svd(M,full_matrices=False);
 good=s>reg
 c=v[good,:].T@((e[:,good].T@tgt)/s[good]); r0=M@c-tgt
 W=np.concatenate([c.reshape(n+m,1,8),u],axis=1).reshape(-1)
 return r0,W,M,e[:,good],s

def norm(B,n,mask):
 x=np.linalg.norm(B,axis=2,keepdims=True)
 B=B/np.maximum(x,1e-100);B[n:]*=mask[1:,:];return B

def fit(B,env,n,m,reg,N):
 ww,q,targ,sel,mask=env; kkk=(q,sel,targ,mask);B=norm(B,n,mask)
 jids=np.arange(24*(n+m)).reshape(n+m,3,8)[:,1:,:].reshape(-1)
 def calc(B):return coefs(B,env,n,m,reg)
 rr,W,M,SB,s=calc(B);er=np.linalg.norm(rr);L=max(1e-8,er*.001); a=0
 for k in range(N):
    if k==0 or changed:
        _,full=wrap(W,kkk,n,0);H=full[:,jids];G=H-SB@(SB.T@H);K=G@G.T
    x=-(G.T@np.linalg.solve(K+L*np.eye(K.shape[0]),rr)).reshape(B.shape); B2=norm(B+x,n,mask)
    gg,Z2,M2,U2,s2=calc(B2);e=np.linalg.norm(gg);changed=e<er
    if changed:
        B=B2;rr=gg;W=Z2;SB=U2;er=e;s=s2;a+=1;L=max(1e-16,L*.75)
        if e<1e-11:break
    else:L*=3
 return B,W,float(er),a,s

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=5);a=pa.parse_args()
 env=init();ww,q,targ,sel,mask=env; print('order5 weights',ww,'dim',2*len(q),flush=True)
 old=np.load('C-FMM-1172-WIP-BEST22.npz');assert list(old['ww'].reshape(-1))==list(np.array(ww).reshape(-1)); B0=old['params'].reshape(6,3,8)[:,1:,:];rng=np.random.default_rng(1173)
 out=[];best=10
 for mode in ('near','random'):
    for i in range(a.loops):
        x=norm(B0.copy(),4,mask)+rng.normal(0,.01*i,size=B0.shape) if mode=='near' else rng.normal(size=B0.shape)
        B,W,er,steps,s=fit(x,env,4,2,1e-12,1900)
        out.append(dict(mode=mode,trial=i,residual=er,accepted=steps,largest=float(np.max(abs(W))),singular=[float(x) for x in s]));print({k:v for k,v in out[-1].items() if k!='singular'},flush=True)
        Path('C-FMM-1173-WIP-ORDER5-VARPRO.json').write_text(json.dumps(out,indent=2)+'\n')
        if er<best:best=er;np.savez('C-FMM-1173-WIP-ORDER5-BEST.npz',B=B,params=W,residual=er,ww=ww)
        if er<1e-10:raise SystemExit
