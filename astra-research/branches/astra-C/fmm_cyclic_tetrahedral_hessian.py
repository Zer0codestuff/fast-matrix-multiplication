"""Reinsert decomposable, volume-one orbit constraints after linear elimination of cubic slots."""
import argparse,json
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_cyclic_tetrahedral_relaxed_cubics import Relax

def tensors():
    mons=list(combinations_with_replacement(range(3),3));m={a:i for i,a in enumerate(mons)}
    L=np.zeros((3,3,3,10),dtype=int)
    for k,t in enumerate(mons):
        for i,j in product(range(3),repeat=2):
            c=t.count(i)*(t.count(j)-(i==j))
            if c<=0:continue
            u=list(t);u.remove(i);u.remove(j);L[i,j,u[0],k]=c
    A=L.reshape(3,3,3,10)
    Z=np.zeros((10,10,10,10),dtype=int)
    for p in permutations(range(3)):
        s=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        for w in product(range(3),repeat=3):
            Z[m[tuple(sorted(w))]]+=s*np.einsum('i,j,k->ijk',*(A[i,p[i],w[i],:] for i in range(3)))
    Z=sum(Z.transpose((0,)+p) for p in permutations((1,2,3)))/6
    base=np.zeros(10);base[m[0,1,2]]=3
    assert np.max(np.abs(np.einsum('abcd,b,c,d->a',Z,base,base,base)-18*base))<1e-8
    return Z,base

class Hess(Relax):
    def __init__(self,outer,drop):
        super().__init__(outer,drop)
        self.Q,self.base=tensors()
        self.pin= -6*np.linalg.pinv(self.tile).reshape(4,10,-1)
    def both(self,x,jac=False):
        z=self.lift(x);y=self.evaluate(z)
        G=self.pin@y+self.base
        den=(1+np.einsum('na,na->n',G,G)/9)**1.5
        R=np.einsum('abcd,nb,nc,nd->na',self.Q,G,G,G)-18*G
        if not jac:return self.left@y,(R/den[:,None]).ravel(),G
        J=self.evaluate(z,True)[:,self.var]
        dG=self.pin@J
        dden=np.einsum('na,nak->nk',G,dG)*(den**(1/3)/3)[:,None]
        hJ=3*np.einsum('abcd,nb,nc,ndk->nak',self.Q,G,G,dG)-18*dG
        hJ=hJ/den[:,None,None]-R[:,:,None]*dden[:,None,:]/den[:,None,None]**2
        return self.left@J,hJ.reshape(40,len(x))

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--resume',required=True);P.add_argument('--runs',type=int,default=3)
    P.add_argument('--nfev',type=int,default=450);P.add_argument('--seed',type=int,default=136)
    P.add_argument('--outer',action='store_true');P.add_argument('--drop',default='0,8')
    P.add_argument('--stages',default='.0001,.001,.01,.1,1,10');a=P.parse_args()
    M=Hess(a.outer,tuple(map(int,a.drop.split(","))));rng=np.random.default_rng(a.seed)
    F=Path(a.out);o=[];B=float('inf')
    Z=np.load(a.resume)['z'][M.var]
    for i in range(a.runs):
        x=Z.copy()
        if i:x+=rng.normal(scale=.02*i,size=x.shape)
        d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
        f,g,c=M.both(x);J,K=M.both(x,True)
        fp,gp,_=M.both(x+h*d);fm,gm,_=M.both(x-h*d)
        err=max(np.linalg.norm(J@d-(fp-fm)/(2*h)),np.linalg.norm(K@d-(gp-gm)/(2*h)))
        assert err<1e-3,err
        for w in map(float,a.stages.split(',')):
            def fun(y,jac):
                p,q,*_=M.both(y,jac)
                return np.concatenate([p,w*q],axis=0)
            try:v=least_squares(lambda y:fun(y,False),x,jac=lambda y:fun(y,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            except (FloatingPointError,np.linalg.LinAlgError,ValueError) as e:
                o.append(dict(i=i,w=w,failed=str(e)));continue
            x=v.x;z=M.lift(x);X,Y=M.coeff(z)
            f,g,c=M.both(x)
            err=(float(np.linalg.norm(f)),float(np.linalg.norm(g)))
            score=float(np.linalg.norm(err))
            line=dict(i=i,w=w,iterations=v.nfev,linear_quotient_residual=err[0],hessian_residual=err[1],
                      composite_unweighted=score,max_cube_factor=float(np.max(np.abs(X))),certified_rank=False)
            o.append(line);print(line,flush=True)
            if score<B:
                B=score;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Y,residual=err,polynomials=c)
            F.write_text(json.dumps(dict(records=o,best=B,certified_rank=False),indent=2))
