"""Rank22 C3 pilot in the tracefree 4-orbit sector with central slice enforced identically."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_ballard_c4_involution import base

class Frame:
    def __init__(self):
        _,R,_,_=base();v=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
        self.e=np.eye(3).ravel()
        t=v@self.e
        self.J=np.diag(np.sign(t[1:]))
        self.A=v[1:].T*np.sqrt(np.abs(t[1:]))[None,:]
        self.B=np.eye(9)[:,np.arange(9).reshape(3,3).T.ravel()]
        B0=self.A@self.J@self.A.T
        u=np.sqrt(t[0])*v[0]
        z=np.linalg.solve(B0,u)
        d=1.0/(1+np.sqrt(1+u@z))
        self.A=(np.eye(9)+d*np.outer(u,z))@self.A
        assert np.max(np.abs(self.A@self.J@self.A.T-self.B))<1e-10
        self.ts=np.diag(self.J)
        self.rot=[tuple(np.roll(np.arange(3),k)) for k in range(3)]
        self.eq=np.array([q for q in product(range(9),repeat=3) if q==min(tuple(q[i] for i in p) for p in self.rot)]).T
        self.E=np.array([int(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in self.eq.T],dtype=float)
        self.weights=np.array([np.sqrt(len(set(tuple(q[i] for i in p) for p in self.rot))) for q in self.eq.T])
        assert len(self.E)==249
        self.W=np.vstack((np.eye(8),np.zeros((1,8))))
        self.W[8,0]=self.W[8,4]=-1
        self.cy=np.array([np.array(R[11+j]).reshape(3,9) for j in range(4)],dtype=float)
        assert not (self.cy@self.e).any()
        self.K=np.zeros((45,10,10));self.I=np.eye(10)
        for k,(i,j) in enumerate(combinations(range(10),2)):
            self.K[k,i,j]=self.ts[j];self.K[k,j,i]=-self.ts[i]
        self.z0=np.hstack((np.zeros(45),self.cy[:,:,:8].ravel()))
    def evaluate(self,z,jac=False):
        K=np.einsum('i,ijk->jk',z[:45],self.K)
        L=np.linalg.inv(self.I-K);O=L@(self.I+K)
        Ai=self.A@O;T=self.e@Ai;g=np.cbrt(self.ts/T)
        V=Ai*g
        C=z[45:].reshape(4,3,8)@self.W.T
        X=np.array([V[self.eq[f],:] for f in range(3)])
        F=np.prod(X,axis=0).sum(axis=1)-self.E
        if jac:
            L0=self.A@L
            DA=L0@self.K@(O+self.I)
            dt=np.einsum('a,iab->ib',self.e,DA)
            DV=DA*g[None,None,:]-(1/3)*V[None,:,:]*(dt/T[None,:])[:,None,:]
            J=np.zeros((249,len(z)))
            for f in range(3):
                tmp=X[(f+1)%3]*X[(f+2)%3]
                J[:,:45]+=np.einsum('ab,iab->ai',tmp,DV[:,self.eq[f],:])
        for p in self.rot:
            D=np.array([C[:,p[j],self.eq[j]] for j in range(3)]) # 3×4×249
            F+=np.prod(D,axis=0).sum(axis=0)
            if jac:
                for f in range(3):
                    tmp=D[(f+1)%3]*D[(f+2)%3]
                    DZ=self.W[self.eq[f]]
                    for j in range(4):
                        k=45+8*(3*j+p[f]);J[:,k:k+8]+=tmp[j,:,None]*DZ
        if jac:return J*self.weights[:,None]
        return F*self.weights
    def coeff(self,z):
        K=np.einsum('i,ijk->jk',z[:45],self.K);O=np.linalg.solve(self.I-K,self.I+K)
        Ai=self.A@O;T=self.e@Ai;g=np.cbrt(self.ts/T)
        A=Ai*g
        return A,z[45:].reshape(4,3,8)@self.W.T

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--nfev',type=int,default=350);P.add_argument('--seed',type=int,default=101);a=P.parse_args()
    M=Frame();F=Path(a.out);o=[];B=float('inf');rng=np.random.default_rng(a.seed)
    for i in range(a.runs):
        z=M.z0.copy()
        if i:z+=np.hstack((rng.normal(scale=.04*i,size=45),rng.normal(scale=.09*i,size=len(z)-45)))
        p=rng.normal(size=len(z));p/=np.linalg.norm(p);eps=1e-6
        d=np.linalg.norm(M.evaluate(z,True)@p-(M.evaluate(z+eps*p)-M.evaluate(z-eps*p))/(2*eps))
        assert d<1e-5,d
        try:v=least_squares(lambda x:M.evaluate(x),z,jac=lambda x:M.evaluate(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        except (FloatingPointError,np.linalg.LinAlgError,ValueError) as e:
            o.append(dict(i=i,failed=str(e)));continue
        X,Y=M.coeff(v.x)
        c0=np.einsum('i,ai,bi->ab',M.e@X,X,X)
        e=float(np.linalg.norm(M.evaluate(v.x)))
        row=dict(i=i,iterations=v.nfev,residual=e,central=float(np.max(np.abs(c0-M.B))),
                 traceless=float(np.max(np.abs(Y@M.e))),absmax=float(max(np.max(np.abs(X)),np.max(np.abs(Y)))),exact=False)
        o.append(row);print(row,flush=True)
        if e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=v.x,cubes=X,orbits=Y,residual=e)
        F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
