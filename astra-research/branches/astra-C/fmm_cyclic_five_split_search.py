"""Numerical constructive search for the trace-active split left by C147/C153."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from sympy import Matrix
from fmm_ballard_c4_involution import base
from fmm_cyclic_exact_central_frame import Frame
import argparse,json

class Split:
    def __init__(self,drop,seed):
        F=Frame();self.eq=F.eq;self.weights=F.weights;self.E=F.E;self.cy=F.cy;self.W=F.W;self.I=F.e
        self.drop=drop;self.rot=[(0,1,2),(1,2,0),(2,0,1)]
        _,R,_,_=base();v=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
        self.v=v[[i for i in range(11) if i not in drop]]
        t=v[seed]/(v[seed]@self.I)
        self.K=np.zeros((8,3,3));k=0
        for i,j in product(range(3),repeat=2):
            if i==j:continue
            self.K[k,i,j]=1;k+=1
        self.K[6,0,0]=1;self.K[6,2,2]=-1;self.K[7,1,1]=1;self.K[7,2,2]=-1
        zp=np.linalg.lstsq(self.W,t-self.I/3,rcond=None)[0]
        self.z=np.r_[np.zeros(48),zp,self.v.ravel()]
        A0=self.evaluate(self.z)
        self.initial=A0
        assert np.max(np.abs(self.actual(self.z)[1].sum(axis=0)))>0
    def gm(self,x,jac=False):
        S=np.einsum('ip,pjk->ijk',x.reshape(6,8),self.K)
        L=np.linalg.inv(np.eye(3)[None,:,:]-S)
        M=L@(np.eye(3)[None,:,:]+S)
        c=np.cbrt(np.linalg.det(M))
        G=M/c[:,None,None]
        if not jac:return G
        J=L[:,None,:,:]@self.K[None,:,:,:]@(M+np.eye(3)[None,:,:])[:,None,:,:]
        tr=np.trace(np.linalg.inv(M)[:,None,:,:]@J,axis1=-1,axis2=-2)/3
        DG=J/c[:,None,None,None]-G[:,None,:,:]*tr[:,:,None,None]
        return G,DG
    def actual(self,x,jac=False):
        if jac:D,DG=self.gm(x[:48],True)
        else:D=self.gm(x[:48])
        t=self.I/3+self.W@x[48:56]
        V=D[0]@self.cy[0]
        C0=V.copy();C0[2]+=t
        C1=V.copy();C1[2]=-t
        Y=np.concatenate([(D[1]@C0)[None,:,:],(D[2]@C1)[None,:,:],D[3:]@self.cy[1:]],axis=0)
        X=x[56:].reshape(7,9)
        if not jac:return X,Y
        F=np.zeros((56,5,3,9))
        Q=DG[0]@self.cy[0];F[:8,0]=D[1]@Q
        Q[:,2]=0;F[:8,1]=D[2]@Q
        F[8:16,0]=DG[1]@C0;F[16:24,1]=DG[2]@C1
        for i in range(3):F[24+8*i:32+8*i,i+2]=DG[i+3]@self.cy[i+1]
        F[48:56,0]=D[1,:,2][None,:,None]*self.W.T[:,None,:]
        F[48:56,1]=-D[2,:,2][None,:,None]*self.W.T[:,None,:]
        return X,Y,F
    def evaluate(self,x,jac=False):
        if jac:X,Y,F=self.actual(x,True)
        else:X,Y=self.actual(x)
        X0=X[:,self.eq]
        R=np.prod(X0,axis=1).sum(axis=0)-self.E
        if jac:
            A=np.zeros((len(R),len(x)))
            for f in range(3):
                w=X0[:,(f+1)%3,:]*X0[:,(f+2)%3,:]
                for i in range(7):
                    A[np.arange(len(R)),56+9*i+self.eq[f]]+=w[i]
        for r in self.rot:
            Z=np.stack([Y[:,r[f],self.eq[f]] for f in range(3)])
            R+=np.prod(Z,axis=0).sum(axis=0)
            if jac:
                for f in range(3):
                    w=Z[(f+1)%3]*Z[(f+2)%3]
                    A[:,:56]+=np.einsum('ia,pia->ap',w,F[:,:,r[f],self.eq[f]])
        if jac:return A*self.weights[:,None]
        return R*self.weights

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--patterns',type=int,default=5)
    P.add_argument('--steps',type=int,default=9);P.add_argument('--nfev',type=int,default=350);P.add_argument('--seed',type=int,default=157)
    a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
    _,R,_,_=base();U0=Matrix(np.array(R[11]).reshape(3,9).tolist())
    V=[(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])]
    sets=[L for L in combinations(range(11),4) if U0.col_join(Matrix([V[i].tolist() for i in L])).rank()==5]
    for i,drop in enumerate(sets[:a.patterns]):
        M=Split(drop,drop[0]);z=M.z.copy();d=rng.normal(size=len(z));d/=np.linalg.norm(d);h=1e-6
        er=np.linalg.norm(M.evaluate(z,True)@d-(M.evaluate(z+h*d)-M.evaluate(z-h*d))/(2*h))
        assert er<1e-5,er
        for k,t in enumerate(np.linspace(0,1,a.steps+1)[1:]):
            Y=(1-t)*M.initial
            v=least_squares(lambda x:M.evaluate(x)-Y,z,jac=lambda x:M.evaluate(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            z=v.x;X,Z=M.actual(z);e=float(np.linalg.norm(M.evaluate(z)-Y));r=float(np.linalg.norm(M.evaluate(z)))
            c=np.einsum('a,ia,ib,ic->bc',M.I,X,X,X)
            orb=lambda Q:sum((Q[r[0]]@M.I)*np.outer(Q[r[1]],Q[r[2]]) for r in M.rot)
            C=orb(Z[0])+orb(Z[1]);J=np.linalg.svd(C,compute_uv=False)
            w=dict(pattern=list(drop),k=k,step=float(t),residual=e,true_residual=r,nfev=v.nfev,
                   split_slice_singular_values=J.tolist(),max_factor=float(max(np.max(np.abs(X)),np.max(np.abs(Z)))),exact=False)
            o.append(w);print(w,flush=True)
            if t==1 and e<B:
                B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Z,residual=e,drop=drop)
            F.write_text(json.dumps(dict(records=o,best=B if np.isfinite(B) else None,exact=False),indent=2))
