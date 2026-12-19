"""Reconstruct local product factors from Hessian jets and restart the exact-wedge search."""
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_cyclic_tetrahedral_all_trace_signatures import Fixed
import argparse,json
MON=list(combinations_with_replacement(range(3),3))
MI={t:i for i,t in enumerate(MON)}

def poly(B):
    C=np.zeros(10)
    for i,j,k in product(range(3),repeat=3):
        C[MI[tuple(sorted((i,j,k)))]]+=3*B[0,i]*B[1,j]*B[2,k]
    return C

def monoval(P,x):
    return sum(c*x[i]*x[j]*x[k] for c,(i,j,k) in zip(P,MON))

def extract(P,rng,n=120):
    ans=None;err=np.inf
    for _ in range(n):
        U,_=np.linalg.qr(rng.normal(size=(3,3)));e=1e-3
        R=[];H=[]
        for s in (0,e,-e):
            v=U[:,1]+s*U[:,2];u=U[:,0]
            Q=np.zeros(4)
            for c,ix in zip(P,MON):
                Q+=c*np.polynomial.polynomial.polymul(np.polynomial.polynomial.polymul([v[ix[0]],u[ix[0]]],[v[ix[1]],u[ix[1]]]),[v[ix[2]],u[ix[2]]])
            if abs(Q[-1])<1e-4:break
            rt=np.sort_complex(np.roots(Q[::-1]))
            if np.max(np.abs(rt.imag))>1e-7:break
            R.append(rt.real);H.append(Q[-1])
        if len(R)!=3:continue
        slope=(R[1]-R[2])/(2*e)
        L=np.array([[1,-r,-s] for r,s in zip(R[0],slope)])@U.T
        L*=np.cbrt(H[0]/3)
        if abs(np.linalg.det(L))<1e-3:continue
        if np.linalg.det(L)<0:L=L[[1,0,2]]
        L/=np.cbrt(np.linalg.det(L))
        a=np.linalg.norm(poly(L)-P)
        if a<err:err=a;ans=L
    if ans is None:
        return None,np.inf
    return ans,err

def cayley(B,Ks):
    b=None;err=np.inf
    for p in ((0,1,2),(1,2,0),(2,0,1)):
        for q in product((1,-1),repeat=2):
            R=np.array((q[0],q[1],q[0]*q[1]))[:,None]*B[list(p)]
            u=np.trace(R);v=(u*u-np.trace(R@R))/2
            for c in np.roots([3,v,-u,-3]):
                if abs(c.imag)>1e-7:continue
                c=c.real;I=np.eye(3);V=c*R+I
                if abs(np.linalg.det(V))<1e-6:continue
                S=np.linalg.solve(V,(c*R-I))
                q0=np.linalg.lstsq(Ks.reshape(8,9).T,S.ravel(),rcond=None)[0]
                z=np.linalg.norm(q0)
                if z<err:err=z;b=q0
    return b,err

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);P.add_argument('--resume',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--nfev',type=int,default=2300);P.add_argument('--seed',type=int,default=137)
    P.add_argument('--outer',action='store_true');P.add_argument('--drop',default='0,8')
    a=P.parse_args();M=Fixed(a.outer,tuple(map(int,a.drop.split(","))));rng=np.random.default_rng(a.seed)
    X=np.load(a.resume);C=X['polynomials'];z0=X['z'].copy();ER=[]
    for j in range(4):
        L,e=extract(C[j],rng)
        if L is None:raise ValueError(f'No real extraction in slot {j}')
        s,f=cayley(L,M.L)
        if s is None:raise ValueError(f'No Cayley chart in slot {j}')
        z0[M.p+8*j:M.p+8*j+8]=s
        ER.append(dict(slot=j,err=float(e),cayley=float(f)))
    F=Path(a.out);o=[];B=float('inf')
    I=float(np.linalg.norm(M.evaluate(z0)));print('local extraction',ER,'true initial',I,flush=True)
    for i in range(a.runs):
        z=z0.copy()
        if i:z+=rng.normal(scale=.008*i,size=z.shape)
        v=least_squares(lambda z:M.evaluate(z),z,jac=lambda z:M.evaluate(z,True),max_nfev=a.nfev,ftol=1e-13,gtol=1e-13,xtol=1e-13)
        X,Y=M.coeff(v.x);e=float(np.linalg.norm(M.evaluate(v.x)))
        line=dict(i=i,iterations=v.nfev,actual_residual=e,initial=I,max_cube_factor=float(np.max(np.abs(X))),
                  max_orbit_factor=float(np.max(np.abs(Y))),certified_rank=False)
        o.append(line);print(line,flush=True)
        if e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=v.x,cubes=X,orbits=Y,residual=e)
        F.write_text(json.dumps(dict(records=o,extraction=ER,best=B,certified_rank=False),indent=2))
