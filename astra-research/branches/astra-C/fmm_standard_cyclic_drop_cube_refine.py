"""Rank22 pilots by dropping one cube from certified standard-cyclic rank23 anchors."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_ballard_standard_cyclic_laderman import seed as laderman
from fmm_ballard_standard_cyclic_two_fixed import seed as two_fixed
import argparse,json

class Drop:
    def __init__(self,X,Y,drop,kind):
        self.X=X[[i for i in range(len(X)) if i!=drop]].astype(float);self.Y=Y.astype(float);self.p=len(Y)
        self.kind=kind;self.rot=[(0,1,2),(1,2,0),(2,0,1)]
        self.eq=np.array([i for i in product(range(9),repeat=3) if i==min(tuple(i[j] for j in q) for q in self.rot)]).T
        self.E=np.array([int(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in self.eq.T],dtype=float)
        self.weights=np.array([np.sqrt(len(set(tuple(q[i] for i in p) for p in self.rot))) for q in self.eq.T])
        self.L=np.zeros((8,3,3));k=0
        for i,j in product(range(3),repeat=2):
            if i==j:continue
            self.L[k,i,j]=1;k+=1
        self.L[6,0,0]=1;self.L[6,2,2]=-1;self.L[7,1,1]=1;self.L[7,2,2]=-1
        if kind=='fixed':
            self.start=np.r_[self.X.ravel(),np.zeros(self.p*8)]
        else:
            self.balance(self.Y)
            self.start=np.r_[self.X.ravel(),self.Y[self.mask]]
        self.initial=self.calc(self.start)
        fixed=X[drop][self.eq]
        assert np.linalg.norm(self.initial+np.prod(fixed,axis=0)*self.weights)<1e-10
    def balance(self,Y):
        for j in (0,1):
            k=np.argmax(np.abs(Y[:,j,:]),axis=1)
            w=Y[np.arange(self.p),j,k]
            Y[:,j,:]/=w[:,None];Y[:,2,:]*=w[:,None]
        self.mask=np.ones_like(Y,dtype=bool)
        for j in (0,1):
            k=np.argmax(np.abs(Y[:,j,:]),axis=1)
            self.mask[np.arange(self.p),j,k]=False
    def decode(self,v,jac=False):
        X=v[:self.X.size].reshape(self.X.shape);c=v[self.X.size:]
        if self.kind=='free':
            Y=np.ones_like(self.Y);Y[self.mask]=c
            return X,Y
        S=np.einsum('ip,pjk->ijk',c.reshape(self.p,8),self.L)
        I=np.eye(3)[None,:,:];N=np.linalg.inv(I-S);G=N@(I+S)
        t=np.cbrt(np.linalg.det(G));T=G/t[:,None,None]
        Y=T@self.Y
        if jac:
            J=N[:,None,:,:]@self.L[None,:,:,:]@(G+I)[:,None,:,:]
            tr=np.trace(np.linalg.inv(G)[:,None,:,:]@J,axis1=-1,axis2=-2)/3
            J=J/t[:,None,None,None]-T[:,None,:,:]*tr[:,:,None,None]
            return X,Y,J@self.Y[:,None,:,:]
        return X,Y
    def calc(self,v,jac=False):
        if jac and self.kind=='fixed':X,Y,H=self.decode(v,True)
        else:X,Y=self.decode(v)
        Z=X[:,self.eq]
        F=np.prod(Z,axis=1).sum(axis=0)-self.E
        if jac:
            J=np.zeros((len(F),len(v)))
            for f in range(3):
                w=Z[:,(f+1)%3,:]*Z[:,(f+2)%3,:]
                for i in range(len(X)):J[np.arange(len(F)),9*i+self.eq[f]]+=w[i]
            if self.kind=='free':
                ix=np.zeros(self.mask.shape,dtype=int)-1;ix[self.mask]=self.X.size+np.arange(self.mask.sum())
        for q in self.rot:
            C=np.stack([Y[:,q[f],self.eq[f]] for f in range(3)])
            F+=np.prod(C,axis=0).sum(axis=0)
            if jac:
                for f in range(3):
                    w=C[(f+1)%3]*C[(f+2)%3]
                    if self.kind=='fixed':
                        D=np.einsum('ipj,ij->jip',H[:,:,q[f],self.eq[f]],w)
                        J[:,self.X.size:]+=D.reshape(len(F),-1)
                    else:
                        for i in range(self.p):
                            r=ix[i,q[f],self.eq[f]];v0=np.flatnonzero(r>=0)
                            J[v0,r[v0]]+=w[i,v0]
        return J*self.weights[:,None] if jac else F*self.weights
    def normalize(self,z):
        if self.kind=='fixed':return z
        X,Y=self.decode(z);self.balance(Y)
        return np.r_[X.ravel(),Y[self.mask]]

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--kind',choices=('fixed','free'),required=True)
    P.add_argument('--seed-family',choices=('six','seven'),required=True);P.add_argument('--steps',type=int,default=10)
    P.add_argument('--runs',type=int,default=2);P.add_argument('--nfev',type=int,default=450);P.add_argument('--seed',type=int,default=181)
    a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
    E=laderman()[:2] if a.seed_family=='six' else two_fixed()
    for i in range(len(E[0])):
      for j in range(a.runs):
        M=Drop(*E,i,a.kind);z=M.start.copy()
        if j:z+=rng.normal(size=z.shape)*.025*j
        d=rng.normal(size=len(z));d/=np.linalg.norm(d);h=1e-6
        er=np.linalg.norm(M.calc(z,True)@d-(M.calc(z+h*d)-M.calc(z-h*d))/(2*h));assert er<1e-5,er
        for k,t in enumerate(np.linspace(0,1,a.steps+1)[1:]):
            Y=(1-t)*M.initial
            v=least_squares(lambda x:M.calc(x)-Y,z,jac=lambda x:M.calc(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            z=M.normalize(v.x);X,Z=M.decode(z);e=float(np.linalg.norm(M.calc(z)-Y));r=float(np.linalg.norm(M.calc(z)))
            c=np.linalg.norm(X,axis=1);d=np.prod(np.linalg.norm(Z,axis=2),axis=1)
            w=dict(drop=i,run=j,k=k,step=float(t),residual=e,true_residual=r,nfev=v.nfev,
                   max_product_norm=float(max(c.max()**3,d.max())),exact=False)
            o.append(w);print(w,flush=True)
            if t==1 and e<B:
                B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Z,residual=e,drop=i)
            F.write_text(json.dumps(dict(records=o,best=B if np.isfinite(B) else None,exact=False),indent=2))
