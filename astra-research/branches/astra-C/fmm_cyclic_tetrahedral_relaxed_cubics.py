"""Eliminate four symmetric orbit corrections as a 40D linear space before fitting moment frames."""
import argparse,json
from itertools import combinations_with_replacement
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_cyclic_tetrahedral_all_trace_signatures import Fixed

class Relax(Fixed):
    def __init__(self,outer,drop):
        super().__init__(outer,drop)
        eq=self.eq;knots=[]
        for i in range(4):
            for a,b,c in combinations_with_replacement(range(3),3):
                X=self.cy[i][[a,b,c]]
                # Symmetric tensors; normalization is immaterial for the span.
                v=sum(X[p[0],eq[0]]*X[p[1],eq[1]]*X[p[2],eq[2]]
                   for p in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)))
                knots.append(v*self.weights)
        V=np.array(knots).T
        Q,R=np.linalg.qr(V,mode='complete')
        assert np.min(np.abs(np.diag(R)))>1e-8
        self.left=Q[:,V.shape[1]:].T
        self.tile=V
        self.var=np.r_[np.arange(self.p),np.arange(self.p+32,len(self.z0))]
        self.start=self.z0[self.var]
        self.F=np.zeros((len(self.z0),len(self.var)))
        self.F[self.var,np.arange(len(self.var))]=1
    def lift(self,x):
        z=self.z0.copy();z[self.var]=x
        return z
    def free(self,x,jac=False):
        z=self.lift(x)
        if jac:return self.left@self.evaluate(z,True)[:,self.var]
        return self.left@self.evaluate(z)
    def fitted_cubics(self,x):
        z=self.lift(x)
        y=self.evaluate(z)
        w=np.linalg.lstsq(self.tile,-y,rcond=None)[0]
        return w.reshape(4,10)

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--nfev',type=int,default=550);P.add_argument('--seed',type=int,default=135)
    P.add_argument('--outer',action='store_true');P.add_argument('--drop',default='0,8')
    P.add_argument('--resume')
    a=P.parse_args();M=Relax(a.outer,tuple(map(int,a.drop.split(","))));rng=np.random.default_rng(a.seed)
    F=Path(a.out);o=[];B=float('inf')
    Z=M.start if a.resume is None else np.load(a.resume)['z'][M.var]
    for i in range(a.runs):
        x=Z.copy()
        if i:x+=rng.normal(scale=.045*(1+i),size=x.shape)
        for j in range(99):
            K=np.einsum('i,ijk->jk',x[:M.p],M.K)
            test=M.e@M.A@np.linalg.solve(M.I-K,M.I+K)
            if np.min(np.abs(test))>=.02:break
            x[:M.p]+=rng.normal(scale=.025+.002*j,size=M.p)
        else:continue
        d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
        err=np.linalg.norm(M.free(x,True)@d-(M.free(x+h*d)-M.free(x-h*d))/(2*h))
        assert err<1e-4,err
        try:v=least_squares(lambda x:M.free(x),x,jac=lambda x:M.free(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        except (FloatingPointError,np.linalg.LinAlgError,ValueError) as e:
            o.append(dict(i=i,failed=str(e)));continue
        z=M.lift(v.x);X,Y=M.coeff(z)
        e=float(np.linalg.norm(M.free(v.x)))
        line=dict(i=i,outer=a.outer,iterations=v.nfev,relaxed_residual=e,certified_rank=False,
                  max_cube_factor=float(np.max(np.abs(X))))
        o.append(line);print(line,flush=True)
        if e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=z,cubes=X,orbits=Y,residual=e,
                cubic_corrections=M.fitted_cubics(v.x))
        F.write_text(json.dumps(dict(records=o,best=B,certified_rank=False),indent=2))
