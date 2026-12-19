"""Six orbit + four cube search via two wedge-preserving trace-active split slots."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_ballard_c4_involution import base
from fmm_cyclic_exact_central_frame import Frame
from sympy import Matrix
import argparse,json

class Double:
    def __init__(self,slots,remain):
        F=Frame();self.eq=F.eq;self.weights=F.weights;self.E=F.E;self.cy=F.cy;self.W=F.W;self.I=F.e
        self.slots=slots;self.others=[i for i in range(4) if i not in slots]
        self.rot=[(0,1,2),(1,2,0),(2,0,1)]
        _,R,_,_=base();v=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
        self.v=v[list(remain)]
        gone=[i for i in range(11) if i not in remain]
        self.K=np.zeros((8,3,3));k=0
        for i,j in product(range(3),repeat=2):
            if i==j:continue
            self.K[k,i,j]=1;k+=1
        self.K[6,0,0]=1;self.K[6,2,2]=-1;self.K[7,1,1]=1;self.K[7,2,2]=-1
        p=[]
        for i in gone[:2]:
            t=v[i]/(v[i]@self.I)
            p.extend(np.linalg.lstsq(self.W,t-self.I/3,rcond=None)[0])
        self.z=np.r_[np.zeros(64),p,self.v.ravel()]
        self.initial=self.evaluate(self.z)
    def gauge(self,x,jac=False):
        S=np.einsum('ip,pjk->ijk',x.reshape(8,8),self.K)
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
        if jac:D,DG=self.gauge(x[:64],True);A=np.zeros((80,6,3,9))
        else:D=self.gauge(x[:64])
        Y=[]
        for j in range(2):
            k=self.slots[j];start=3*j
            t=self.I/3+self.W@x[64+8*j:72+8*j]
            U=D[start]@self.cy[k]
            C0=U.copy();C0[2]+=t
            C1=U.copy();C1[2]=-t
            Y.append(D[start+1]@C0);Y.append(D[start+2]@C1)
            if jac:
                Q=DG[start]@self.cy[k];A[8*start:8*start+8,2*j]=D[start+1]@Q
                Q[:,2]=0;A[8*start:8*start+8,2*j+1]=D[start+2]@Q
                A[8*start+8:8*start+16,2*j]=DG[start+1]@C0;A[8*start+16:8*start+24,2*j+1]=DG[start+2]@C1
                A[64+8*j:72+8*j,2*j]=D[start+1,:,2][None,:,None]*self.W.T[:,None,:]
                A[64+8*j:72+8*j,2*j+1]=-D[start+2,:,2][None,:,None]*self.W.T[:,None,:]
        for j,i in enumerate(self.others):
            Y.append(D[6+j]@self.cy[i])
            if jac:A[48+8*j:56+8*j,4+j]=DG[6+j]@self.cy[i]
        X=x[80:].reshape(4,9);Y=np.array(Y)
        return (X,Y,A) if jac else (X,Y)
    def evaluate(self,x,jac=False):
        if jac:X,Y,F=self.actual(x,True)
        else:X,Y=self.actual(x)
        X0=X[:,self.eq]
        R=np.prod(X0,axis=1).sum(axis=0)-self.E
        if jac:
            A=np.zeros((len(R),len(x)))
            for f in range(3):
                w=X0[:,(f+1)%3,:]*X0[:,(f+2)%3,:]
                for i in range(4):A[np.arange(len(R)),80+9*i+self.eq[f]]+=w[i]
        for r in self.rot:
            Z=np.stack([Y[:,r[f],self.eq[f]] for f in range(3)])
            R+=np.prod(Z,axis=0).sum(axis=0)
            if jac:
                for f in range(3):
                    w=Z[(f+1)%3]*Z[(f+2)%3]
                    A[:,:80]+=np.einsum('ia,pia->ap',w,F[:,:,r[f],self.eq[f]])
        return A*self.weights[:,None] if jac else R*self.weights

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--slots',default='0,1');P.add_argument('--steps',type=int,default=9)
    P.add_argument('--nfev',type=int,default=400);P.add_argument('--seed',type=int,default=175)
    a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
    slots=tuple(map(int,a.slots.split(',')))
    _,R,_,_=base();V=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
    signs=np.sign(V@np.eye(3).ravel())
    # Choose the four kept cubics to avoid highly ill-conditioned central residuals at the starting point.
    P0=np.eye(9)[np.arange(9).reshape(3,3).T.ravel()]
    remain=[]
    for I in combinations(range(11),4):
        T=V[list(I)];B0=P0-np.einsum('i,ij,ik->jk',signs[list(I)],T,T)
        D=np.linalg.svd(B0,compute_uv=False)
        remain.append((float(np.linalg.norm(D[8:])),I))
    for k,(_,I) in enumerate(sorted(remain)[:a.runs]):
        M=Double(slots,I);z=M.z.copy();d=rng.normal(size=len(z));d/=np.linalg.norm(d);h=1e-6
        er=np.linalg.norm(M.evaluate(z,True)@d-(M.evaluate(z+h*d)-M.evaluate(z-h*d))/(2*h));assert er<1e-5,er
        for j,t in enumerate(np.linspace(0,1,a.steps+1)[1:]):
            Y=(1-t)*M.initial
            v=least_squares(lambda x:M.evaluate(x)-Y,z,jac=lambda x:M.evaluate(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            z=v.x;X,Z=M.actual(z);e=float(np.linalg.norm(M.evaluate(z)-Y));r=float(np.linalg.norm(M.evaluate(z)))
            c=np.einsum('a,ia,ib,ic->bc',M.I,X,X,X)
            orb=lambda Q:sum((Q[r[0]]@M.I)*np.outer(Q[r[1]],Q[r[2]]) for r in M.rot)
            C=sum((orb(A) for A in Z[:4]),np.zeros((9,9)))
            w=dict(pattern=list(I),k=k,step=float(t),residual=e,true_residual=r,nfev=v.nfev,
                   split_slice_singular_values=np.linalg.svd(C,compute_uv=False).tolist(),
                   max_factor=float(max(np.max(np.abs(X)),np.max(np.abs(Z)))),exact=False)
            o.append(w);print(w,flush=True)
            if t==1 and e<B:
                B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Z,residual=e,remain=I)
            F.write_text(json.dumps(dict(records=o,best=B if np.isfinite(B) else None,exact=False),indent=2))
