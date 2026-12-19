"""Actual commutator matching, not only the linear Gauss shadow; seek new rank-ten branches."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement,permutations
import argparse,json
import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import null_space
from fmm_ballard_c4_involution import base
from fmm_cyclic_tetrahedral_hessian import tensors

class Full:
    def __init__(self):
        _,R,_,_=base();V=np.array(R).reshape(23,3,9)
        self.T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
        self.B=B=np.eye(9,dtype=float)[np.arange(9).reshape(3,3).T.ravel()]
        U=V[11:15]
        self.T=np.array([sum(np.einsum('i,j,k->ijk',*(U[m][z] for z in q)) for q in set(permutations(k)))
          for m in range(4) for k in combinations_with_replacement(range(3),3)],float)
        J=list(combinations(range(9),2))
        D=np.array([(i,j,k,l) for (i,j),(k,l) in combinations_with_replacement(J,2)])
        self.i,self.j,self.k,self.l=D.T
        self.Ta,self.Tb,self.Tc,self.Td=self.vectors(self.T)
        self.Y=np.flatnonzero([i%10!=6 for i in range(40)])
        self.E=null_space(np.eye(3).ravel()[None,:]);Q=self.E
        self.H=np.array([np.outer(Q[:,a],Q[:,b])+(np.outer(Q[:,b],Q[:,a]) if a!=b else 0)
                   for a,b in combinations_with_replacement(range(8),2)])
        self.H1=self.H[:,self.i,self.k].T;self.H2=self.H[:,self.j,self.l].T
        self.H3=self.H[:,self.j,self.k].T;self.H4=self.H[:,self.i,self.l].T
        self.W=np.column_stack(([0,0,0,1,0,0,0,0,0],[0,1,-1,0,1,-1,0,1,-1],[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,1,-1,0]))
        self.hess,self.hbase=tensors()
        self.cmult=np.array([6,3,3,3,6,3,6,3,3,6],float)
        # Basis tensors use distinct permutations only: evaluations count 1 (pure), 3 (two equal), 6 (distinct).
        self.cmult=np.array([len(set(permutations(v))) for v in combinations_with_replacement(range(3),3)],float)
    def vectors(self,T):
        i,j,k,l=self.i,self.j,self.k,self.l
        return T[...,i,k,:]@self.B,T[...,j,l,:],T[...,j,k,:]@self.B,T[...,i,l,:]
    def delta(self,a,b,c,d,da,db,dc,dd):
        return np.einsum('fi,sfi->sf',a,db)+np.einsum('fi,sfi->sf',b,da)-np.einsum('fi,sfi->sf',c,dd)-np.einsum('fi,sfi->sf',d,dc)
    def curve(self,T,D=None):
        a,b,c,d=self.vectors(T)
        if D is None:return np.sum(a*b-c*d,axis=1)
        return self.delta(a,b,c,d,*D).T
    def seed(self,a,b,c):
        eta=a*c;sgn=-int(np.sign(eta))
        h=(np.outer(self.W[:,0],self.W[:,1])+np.outer(self.W[:,1],self.W[:,0])+eta*(
          np.outer(self.W[:,2],self.W[:,3])+np.outer(self.W[:,3],self.W[:,2])))/np.sqrt(abs(eta))
        v=np.linalg.lstsq(self.H.reshape(36,81).T,h.ravel(),rcond=None)[0]
        s=np.zeros(40);s[np.arange(4)*10+6]=[a,b,c,1/(a*b*c)]
        return np.r_[s,v],sgn
    def current(self,z):
        return self.T0+np.einsum('i,iabc->abc',z[:40],self.T)
    def gauss(self,z,sgn,jac=False):
        T=self.current(z)
        a,b,c,d=(H@z[40:] for H in (self.H1,self.H2,self.H3,self.H4))
        if jac:
            C=self.curve(T,(self.Ta,self.Tb,self.Tc,self.Td))
            G=sgn*(a[:,None]*self.H2+b[:,None]*self.H1-c[:,None]*self.H4-d[:,None]*self.H3)
            return np.hstack((C,-G))
        return self.curve(T)-sgn*(a*b-c*d)
    def silent(self,z,jac=False):
        f=self.E@z[40:]
        T=self.current(z)-np.einsum('i,j,k->ijk',f,f,f)
        if jac:
            D=-(np.einsum('ia,j,k->aijk',self.E,f,f)+np.einsum('i,ja,k->aijk',f,self.E,f)+np.einsum('i,j,ka->aijk',f,f,self.E))
            return self.curve(T,tuple(np.concatenate((old,new),axis=0) for old,new in zip(
                (self.Ta,self.Tb,self.Tc,self.Td),self.vectors(D))))
        return self.curve(T)
    def factor_eq(self,z,jac=False):
        # T is the cube residual; an added symmetric correction there is subtracted from the orbit.
        C=self.hbase-z[:40].reshape(4,10)*self.cmult
        if not jac:return ((np.einsum('abcd,nb,nc,nd->na',self.hess,C,C,C)-18*C)/18).ravel()
        D=(np.einsum('abcd,nb,nc->nad',self.hess,C,C)/6-np.eye(10)[None,:,:])*(-self.cmult[None,None,:])
        J=np.zeros((40,len(z)))
        for j in range(4):J[10*j:10*j+10,10*j:10*j+10]=D[j]
        return J

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=10)
    P.add_argument('--nfev',type=int,default=650);P.add_argument('--seed',type=int,default=154)
    P.add_argument('--kind',choices=('gauss','silent'),required=True)
    P.add_argument('--factor',type=float,default=0);P.add_argument('--resume')
    a=P.parse_args();M=Full();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf');solutions=[]
    Z,sgn=M.seed(2,3,5);assert np.linalg.norm(M.gauss(Z,sgn))<1e-10
    for i in range(a.runs):
        if a.kind=='gauss':
            if a.resume:
                D=np.load(a.resume);z=D['z'].copy();sgn=int(D['sign'])
                if i:z+=rng.normal(scale=.03*i,size=len(z))
            elif i==0:z=Z.copy()
            elif i<5:z=Z+rng.normal(scale=.1*i,size=len(Z))
            else:
                z=rng.normal(scale=.6,size=76);sgn=1 if i%2 else -1
            q=lambda x,jac:M.gauss(x,sgn,jac)
        else:
            z=rng.normal(scale=.6,size=48);sgn=1;q=M.silent
        def fun(x,jac):
            if a.factor:return np.concatenate((q(x,jac),a.factor*M.factor_eq(x,jac)),axis=0)
            return q(x,jac)
        d=rng.normal(size=len(z));d/=np.linalg.norm(d);h=1e-6
        er=np.linalg.norm(fun(z,True)@d-(fun(z+h*d,False)-fun(z-h*d,False))/(2*h))
        assert er<1e-4,er
        v=least_squares(lambda x:fun(x,False),z,jac=lambda x:fun(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        e=float(np.linalg.norm(q(v.x,False)));f=float(np.linalg.norm(M.factor_eq(v.x)))
        row=dict(sign=sgn,run=i,nfev=v.nfev,curvature=e,local_factor_constraint=f,
                 correction_norm=float(np.linalg.norm(v.x[:40])),outside_pure_cube_slice=float(np.linalg.norm(v.x[M.Y])),
                 jac_rank=int((np.linalg.svd(q(v.x,True),compute_uv=False)>1e-7).sum()),exact=False)
        o.append(row);print(row,flush=True)
        if e<1e-8:
            solutions.append(np.r_[i,sgn,v.x]);np.savez_compressed(F.with_suffix('.solutions.npz'),solutions=np.array(solutions))
        s=e+(f if a.factor else 0)
        if s<B:
            B=s;np.savez_compressed(F.with_suffix('.best.npz'),z=v.x,residual=e,sign=sgn)
        F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
