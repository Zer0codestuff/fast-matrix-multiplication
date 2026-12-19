"""Bound the polynomial charts while fitting the unnormalized Hessian identities."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_cyclic_tetrahedral_hessian import Hess

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--resume',required=True);P.add_argument('--runs',type=int,default=3)
    P.add_argument('--nfev',type=int,default=650);P.add_argument('--seed',type=int,default=136)
    P.add_argument('--outer',action='store_true');P.add_argument('--drop',default='8')
    P.add_argument('--stages',default='.0001,.001,.01,.1,1,10');P.add_argument('--cap',type=float,default=15);a=P.parse_args()
    M=Hess(a.outer,tuple(map(int,a.drop.split(","))));rng=np.random.default_rng(a.seed)
    F=Path(a.out);o=[];B=float('inf')
    Z=np.load(a.resume)['z'][M.var]
    for i in range(a.runs):
        x=Z.copy()
        if i:x+=rng.normal(scale=.02*i,size=x.shape)
        def local(y,jac):
            z=M.lift(y);r=M.evaluate(z)
            G=M.pin@r+M.base
            N=np.linalg.norm(G,axis=1)
            raw=(np.einsum('abcd,nb,nc,nd->na',M.Q,G,G,G)-18*G)/18
            h=np.maximum(N-a.cap,0)
            if jac:
                J=M.evaluate(z,True)[:,M.var]
                dG=M.pin@J
                K=np.einsum('abcd,nb,nc,ndk->nak',M.Q,G,G,dG)/6-dG
                hJ=np.einsum('na,nak->nk',G,dG)*(h>0)[:,None]/np.maximum(N,1e-10)[:,None]
                return M.left@J,K.reshape(40,len(x)),hJ,G
            return M.left@r,raw.ravel(),h,G
        d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
        F0,G0,H0,_=local(x,True)
        FP,GP,HP,_=local(x+h*d,False);FM,GM,HM,_=local(x-h*d,False)
        er=max(np.linalg.norm(J@d-(p-m)/(2*h)) for J,p,m in zip((F0,G0,H0),(FP,GP,HP),(FM,GM,HM)))
        assert er<2e-2,er
        for w in map(float,a.stages.split(',')):
            def fun(y,jac):
                p,q,h,_=local(y,jac)
                return np.concatenate([p,w*q,.1*h],axis=0)
            try:v=least_squares(lambda y:fun(y,False),x,jac=lambda y:fun(y,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            except (FloatingPointError,np.linalg.LinAlgError,ValueError) as e:
                o.append(dict(i=i,w=w,failed=str(e)));continue
            x=v.x;z=M.lift(x);X,Y=M.coeff(z)
            f,g,h,c=local(x,False)
            err=(float(np.linalg.norm(f)),float(np.linalg.norm(g)),float(np.linalg.norm(h)))
            score=float(np.linalg.norm(err))
            line=dict(i=i,w=w,iterations=v.nfev,linear_quotient_residual=err[0],hessian_residual_over18=err[1],
                      composite_unweighted=score,max_cube_factor=float(np.max(np.abs(X))),orbit_cubic_norms=np.linalg.norm(c,axis=1).tolist(),certified_rank=False)
            o.append(line);print(line,flush=True)
            if score<B:
                B=score;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Y,residual=err,polynomials=c)
            F.write_text(json.dumps(dict(records=o,best=B,certified_rank=False),indent=2))
