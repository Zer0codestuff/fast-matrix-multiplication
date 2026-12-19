"""Non-cyclic rank-12 homotopy on the tracefree complement of the exact ten-cube family."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import null_space
import argparse,json
from fmm_ballard_c4_involution import base

class CP:
    def __init__(self,Q):
        Q=Q.copy();r,_,n=Q.shape
        self.R=r;self.n=n
        for j in (0,1):
            k=np.argmax(np.abs(Q[:,j,:]),axis=1)
            w=Q[np.arange(r),j,k]
            Q[:,j,:]/=w[:,None];Q[:,2,:]*=w[:,None]
        self.base=Q
        self.mask=np.ones_like(Q,dtype=bool)
        for j in (0,1):
            k=np.argmax(np.abs(Q[:,j,:]),axis=1)
            self.mask[np.arange(r),j,k]=False
        self.start=Q[self.mask]
        self.i,self.j,self.k=np.indices((n,n,n))
        self.IX=np.arange(n**3).reshape((n,n,n))
    def lift(self,x):
        A=self.base.copy();A[self.mask]=x;return A
    def fun(self,x,T):
        A=self.lift(x);return (np.einsum('ia,ib,ic->abc',A[:,0],A[:,1],A[:,2])-T).ravel()
    def jac(self,x):
        Q=self.lift(x);n=self.n;r=self.R
        J=np.zeros((n**3,r,3,n))
        for k in range(r):
            a,b,c=Q[k]
            J[self.IX,k,0,self.i]=b[None,:,None]*c[None,None,:]
            J[self.IX,k,1,self.j]=a[:,None,None]*c[None,None,:]
            J[self.IX,k,2,self.k]=a[:,None,None]*b[None,:,None]
        return J[:,self.mask]

def run(args):
    F=Path(args.out);rng=np.random.default_rng(args.seed)
    _,R,_,_=base();V=np.array(R).reshape(23,3,9)
    W=null_space(np.eye(3).ravel()[None,:])
    B=V[11:]@W;U=(V[11:15]@W)[:,1,:]
    T=np.einsum('ia,ib,ic->abc',B[:,0],B[:,1],B[:,2])
    t=np.array([float(i) for i in args.point.split(',')]);assert abs(t.prod()-1)<1e-8
    Z=np.einsum('i,ia,ib,ic->abc',t,U,U,U)
    best=float('inf');records=[]
    for rep in range(args.runs):
        Q=B.copy()
        if rep:Q+=rng.normal(size=Q.shape)*.025*rep
        for s in np.linspace(0,1,args.steps+1)[1:]:
            M=CP(Q);target=T-s*Z
            x=M.start;d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
            err=np.linalg.norm(M.jac(x)@d-(M.fun(x+h*d,target)-M.fun(x-h*d,target))/(2*h))
            assert err<1e-4,err
            q=least_squares(lambda x:M.fun(x,target),x,jac=M.jac,method='lm',max_nfev=args.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            Q=M.lift(q.x);e=float(np.linalg.norm(M.fun(q.x,target)))
            norms=np.linalg.norm(Q,axis=2);v=np.prod(norms,axis=1);Q*=np.cbrt(v)[:,None,None]/norms[:,:,None]
            row=dict(run=rep,step=float(s),residual=e,iterations=q.nfev,max_product_norm=float(v.max()),exact=False)
            records.append(row);print(row,flush=True)
            if s==1 and e<best:
                best=e;np.savez_compressed(F.with_suffix('.best.npz'),factors=Q@W.T,point=t,residual=e)
            F.write_text(json.dumps(dict(records=records,best=(best if np.isfinite(best) else None),exact=False),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--point',default='1,1,1,1')
    P.add_argument('--nfev',type=int,default=325);P.add_argument('--steps',type=int,default=12);P.add_argument('--runs',type=int,default=3)
    P.add_argument('--seed',type=int,default=146);run(P.parse_args())
