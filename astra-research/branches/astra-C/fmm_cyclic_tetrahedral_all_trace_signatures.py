"""Constrained C3 rank22 pilot: exact wedge and exact central slice by construction."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import null_space
from fmm_ballard_c4_involution import base
from fmm_cyclic_exact_central_frame import Frame

class Fixed(Frame):
    def __init__(self,outer,drop):
        super().__init__()
        self.outer=outer
        self.jac_indices=[np.roll(np.arange(3),i) for i in range(3)]
        self.extra=len(drop)==2
        n=11-len(drop)
        if tuple(drop)!=(0,):
            _,R,_,_=base()
            cube=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
            I=[i for i in range(11) if i not in drop]
            t=cube[I]@self.e
            self.ts=np.sign(t);self.J=np.diag(self.ts)
            A=cube[I].T*np.sqrt(np.abs(t))[None,:]
            B0=A@self.J@A.T
            s,T=np.linalg.eigh(B0)
            q,U=np.linalg.eigh(self.B)
            zeros=np.flatnonzero(np.abs(s)<1e-8)
            if len(zeros):
                assert n==10 and len(zeros)==1
                missing=-1 if (s<-1e-8).sum()<3 else 1
                Q=null_space(A@self.J)
                D,L=np.linalg.eigh(Q.T@self.J@Q)
                j=np.argmax(D*missing)
                if D[j]*missing>1e-8:
                    a0=(Q@L[:,j])/np.sqrt(np.abs(D[j]))
                    A=A+np.outer(T[:,zeros[0]],a0)
                else:
                    options=[i for i,q0 in enumerate(self.ts) if q0==missing]
                    z=T[:,zeros[0]]
                    k=max(options,key=lambda i:abs(z@A[:,i]))
                    assert abs(z@A[:,k])>1e-8
                    A[:,k]*=1.2
                B0=A@self.J@A.T
                s,T=np.linalg.eigh(B0)
            assert np.array_equal(np.sign(q),np.sign(s)),(s,q)
            self.A=(U*np.sqrt(np.abs(q/s))[None,:])@T.T@A
            assert np.max(np.abs(self.A@self.J@self.A.T-self.B))<1e-8
            self.K=np.zeros((n*(n-1)//2,n,n));self.I=np.eye(n)
            for k,(i,j) in enumerate(combinations(range(n),2)):
                self.K[k,i,j]=self.ts[j];self.K[k,j,i]=-self.ts[i]
        self.p=n*(n-1)//2
        self.z0=np.zeros(self.p+32+8*self.extra)
        if self.extra:
            _,R,_,_=base()
            v=np.array(R[drop[-1]][0],dtype=float).ravel()
            v-=(self.e@v)*self.e/3
            self.z0[-8:]=v[:8]
        self.L=np.zeros((8,3,3))
        k=0
        for i,j in product(range(3),repeat=2):
            if i==j:continue
            self.L[k,i,j]=1;k+=1
        self.L[6,0,0]=1;self.L[6,2,2]=-1;self.L[7,1,1]=1;self.L[7,2,2]=-1
        if outer:
            # Graph automorphism of sl3, extended by fixing I.
            A=np.eye(9) - 2*np.eye(3).ravel()[:,None]*np.eye(3).ravel()[None,:]/3
            # This A is the negative of the graph extension, before transpose.
            A=-A[:,np.arange(9).reshape(3,3).T.ravel()]
            target=np.zeros((9,9,9))
            for a,b,c in product(range(3),repeat=3):
                target+=A[:,3*a+b][:,None,None]*A[:,3*b+c][None,:,None]*A[:,3*c+a][None,None,:]
            self.E=target[tuple(self.eq)]
    def coeff(self,z):
        K=np.einsum('i,ijk->jk',z[:self.p],self.K)
        L=np.linalg.inv(self.I-K);O=L@(self.I+K)
        Ai=self.A@O;T=self.e@Ai;g=np.cbrt(self.ts/T)
        V=Ai*g
        S=np.einsum('ik,kab->iab',z[self.p:self.p+32].reshape(4,8),self.L)
        B=np.linalg.inv(np.eye(3)[None,:,:]-S)@(np.eye(3)[None,:,:]+S)
        s=np.cbrt(np.linalg.det(B))
        C=B@self.cy/s[:,None,None]
        if self.extra:V=np.column_stack((V,self.W@z[-8:]))
        return V,C
    def evaluate(self,z,jac=False):
        K=np.einsum('i,ijk->jk',z[:self.p],self.K)
        L=np.linalg.inv(self.I-K);O=L@(self.I+K)
        Ai=self.A@O;T=self.e@Ai;g=np.cbrt(self.ts/T)
        V=Ai*g
        S=np.einsum('ik,kab->iab',z[self.p:self.p+32].reshape(4,8),self.L)
        Q=np.linalg.inv(np.eye(3)[None,:,:]-S)
        B=Q@(np.eye(3)[None,:,:]+S)
        s=np.cbrt(np.linalg.det(B))
        W=B/s[:,None,None]
        C=W@self.cy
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
                J[:,:self.p]+=np.einsum('ab,iab->ai',tmp,DV[:,self.eq[f],:])
            DB=Q[:,None,:,:]@self.L[None,:,:,:]@(B+np.eye(3)[None,:,:])[:,None,:,:]
            tr=np.trace(np.linalg.inv(B)[:,None,:,:]@DB,axis1=-1,axis2=-2)/3
            DW=DB/s[:,None,None,None]-W[:,None,:,:]*tr[:,:,None,None]
            DC=DW@self.cy[:,None,:,:]
        for p in self.rot:
            D=np.array([C[:,p[j],self.eq[j]] for j in range(3)])
            F+=np.prod(D,axis=0).sum(axis=0)
            if jac:
                for f in range(3):
                    tmp=D[(f+1)%3]*D[(f+2)%3]
                    for j in range(4):
                        k=self.p+8*j
                        J[:,k:k+8]+=tmp[j,:,None]*DC[j,:,p[f],self.eq[f]]
        if self.extra:
            extra=self.W@z[-8:]
            W=extra[self.eq]
            F+=np.prod(W,axis=0)
            if jac:
                for f in range(3):J[:,-8:]+=(W[(f+1)%3]*W[(f+2)%3])[:,None]*self.W[self.eq[f]]
        if jac:return J*self.weights[:,None]
        return F*self.weights

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--nfev',type=int,default=350);P.add_argument('--seed',type=int,default=103);P.add_argument('--outer',action='store_true');P.add_argument('--drop',default='0,8');a=P.parse_args()
    M=Fixed(a.outer,tuple(map(int,a.drop.split(","))));F=Path(a.out);o=[];B=float('inf');rng=np.random.default_rng(a.seed)
    for i in range(a.runs):
        z=M.z0.copy()
        if i:z+=np.hstack((rng.normal(scale=.04*i,size=M.p),rng.normal(scale=.08*i,size=len(z)-M.p)))
        for j in range(99):
            K=np.einsum('i,ijk->jk',z[:M.p],M.K)
            test=M.e@M.A@np.linalg.solve(M.I-K,M.I+K)
            if np.min(np.abs(test))>=.025:break
            z[:M.p]+=rng.normal(scale=.03+.003*j,size=M.p)
        else:continue
        p=rng.normal(size=len(z));p/=np.linalg.norm(p);eps=1e-6
        d=np.linalg.norm(M.evaluate(z,True)@p-(M.evaluate(z+eps*p)-M.evaluate(z-eps*p))/(2*eps))
        assert d<1e-4,d
        try:v=least_squares(lambda x:M.evaluate(x),z,jac=lambda x:M.evaluate(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        except (FloatingPointError,np.linalg.LinAlgError,ValueError) as e:
            o.append(dict(i=i,failed=str(e)));continue
        X,Y=M.coeff(v.x)
        c0=np.einsum('i,ai,bi->ab',M.e@X,X,X)
        e=float(np.linalg.norm(M.evaluate(v.x)))
        row=dict(i=i,outer=a.outer,iterations=v.nfev,residual=e,central=float(np.max(np.abs(c0-M.B))),
                 traceless=float(np.max(np.abs(Y@M.e))),absmax=float(max(np.max(np.abs(X)),np.max(np.abs(Y)))),exact=False)
        o.append(row);print(row,flush=True)
        if e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=v.x,cubes=X,orbits=Y,residual=e)
        F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
