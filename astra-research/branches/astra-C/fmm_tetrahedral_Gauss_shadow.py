"""Curvature invariants eliminate all 40 local cubic variables before a real Gauss test."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import least_squares
import argparse,json
from fmm_ballard_c4_involution import base

class Shadow:
    def __init__(self):
        _,R,_,_=base();V=np.array(R).reshape(23,3,9)
        T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
        self.B=B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
        U=V[11:15]
        T=[T0]+[sum(np.einsum('i,j,k->ijk',*(U[m][z] for z in q)) for q in set(permutations(k)))
          for m in range(4) for k in combinations_with_replacement(range(3),3)]
        J=list(combinations(range(9),2))
        D=np.array([(i,j,k,l) for (i,j),(k,l) in combinations_with_replacement(J,2)])
        self.i,self.j,self.k,self.l=D.T
        def cur(A,C):
            i,j,k,l=self.i,self.j,self.k,self.l
            return np.sum((A[i,k]@B)*C[j,l],axis=1)-np.sum((A[j,k]@B)*C[i,l],axis=1)
        V0=cur(T0,T0);self.C0=V0
        O=[]
        for a,b in combinations_with_replacement(range(41),2):
            if a==b==0:continue
            R=cur(T[a],T[b])
            if a!=b:R+=cur(T[b],T[a])
            O.append(R)
        _,S,Q=np.linalg.svd(np.array(O),full_matrices=False)
        self.r=int((S>1e-8).sum());assert self.r==260,(self.r,S[255:265])
        self.N=Q[self.r:]
        self.target=self.N@V0
        E=null_space(np.eye(3).ravel()[None,:]);self.E=E
        self.H=np.array([np.outer(E[:,a],E[:,b])+(np.outer(E[:,b],E[:,a]) if a!=b else 0)
                   for a,b in combinations_with_replacement(range(8),2)])
        self.W=np.column_stack(([0,0,0,1,0,0,0,0,0],[0,1,-1,0,1,-1,0,1,-1],[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,1,-1,0]))
        self.W0=np.linalg.qr(self.W)[0]
        self.H1=self.H[:,self.i,self.k].T;self.H2=self.H[:,self.j,self.l].T
        self.H3=self.H[:,self.j,self.k].T;self.H4=self.H[:,self.i,self.l].T
    def HF(self,G):
        return np.linalg.lstsq(self.H.reshape(36,81).T,G.ravel(),rcond=None)[0]
    def seed(self,eta):
        p,q,r,s=self.W.T
        h=(np.outer(p,q)+np.outer(q,p)+eta*(np.outer(r,s)+np.outer(s,r)))/np.sqrt(abs(eta))
        return self.HF(h)
    def gauss(self,z,sgn,jac=False):
        a,b,c,d=(H@z for H in (self.H1,self.H2,self.H3,self.H4))
        if jac:
            return sgn*self.N@(a[:,None]*self.H2+b[:,None]*self.H1-c[:,None]*self.H4-d[:,None]*self.H3)
        return sgn*self.N@(a*b-c*d)-self.target
    def silent(self,z,jac=False):
        y=z[:8];norm=np.linalg.norm(y);f=self.E@y/norm
        Jf=self.E/norm-np.outer(f,y)/(norm**2)
        p,q,r,s=(f[x] for x in (self.i,self.j,self.k,self.l))
        a,b,c,d=(H@z[8:] for H in (self.H1,self.H2,self.H3,self.H4))
        C=p*r*b+q*s*a-q*r*d-p*s*c
        if not jac:return self.N@C-self.target
        K=(p*r)[:,None]*self.H2+(q*s)[:,None]*self.H1-(q*r)[:,None]*self.H4-(p*s)[:,None]*self.H3
        P=(r*b-s*c)[:,None]*Jf[self.i]+(s*a-r*d)[:,None]*Jf[self.j]+(p*b-q*d)[:,None]*Jf[self.k]+(q*a-p*c)[:,None]*Jf[self.l]
        return self.N@np.hstack((P,K))

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=10)
    P.add_argument('--nfev',type=int,default=650);P.add_argument('--seed',type=int,default=152)
    P.add_argument('--kind',choices=('gauss','silent'),required=True)
    a=P.parse_args();M=Shadow();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
    for sgn in ((-1,1) if a.kind=='gauss' else (1,)):
        assert np.linalg.norm(M.gauss(M.seed(-sgn*2),sgn))<1e-10
        for i in range(a.runs):
            if a.kind=='gauss':
                z=M.seed(-sgn*2)
                if i:z=(z+rng.normal(scale=.25*i,size=36)) if i<4 else rng.normal(scale=.7,size=36)
                fun=lambda x,jac:M.gauss(x,sgn,jac)
            else:
                z=rng.normal(size=44);fun=M.silent
            d=rng.normal(size=len(z));d/=np.linalg.norm(d);h=1e-6
            er=np.linalg.norm(fun(z,True)@d-(fun(z+h*d,False)-fun(z-h*d,False))/(2*h))
            assert er<1e-5,er
            v=least_squares(lambda x:fun(x,False),z,jac=lambda x:fun(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            e=float(np.linalg.norm(fun(v.x,False)))
            A=np.einsum('i,ijk->jk',v.x[-36:],M.H)
            U0=M.W0@M.W0.T
            row=dict(sign=sgn,run=i,nfev=v.nfev,residual=e,norm_H=float(np.linalg.norm(A)),
                     norm_outside_known_W=float(np.linalg.norm(A-U0@A@U0)),H_singular_values=np.linalg.svd(A,compute_uv=False).tolist(),
                     jac_rank=int((np.linalg.svd(fun(v.x,True),compute_uv=False)>1e-7).sum()),exact=False)
            o.append(row);print(row,flush=True)
            if e<B:
                B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=v.x,H=A,residual=e,sign=sgn)
            F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
