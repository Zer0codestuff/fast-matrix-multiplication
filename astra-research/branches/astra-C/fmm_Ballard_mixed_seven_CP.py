"""Non-cyclic rank-shortening pilots for one-term reallocation charts not excluded by Koszul."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--steps',type=int,default=10)
P.add_argument('--nfev',type=int,default=600);P.add_argument('--drops',type=int,default=3)
P.add_argument('--noise',type=float,default=.035);P.add_argument('--seed',type=int,default=198)
P.add_argument('--only',type=int)
a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
C,U=seed()
T1=np.concatenate([np.repeat(C[:,None,:],3,axis=1)]+[np.roll(U[:3],i,axis=1) for i in range(3)])
T2=np.concatenate([np.roll(U[3:],i,axis=1) for i in range(3)])
fac=np.concatenate((T1,T2)).astype(float)
S1=tuple(range(len(T1)));S2=tuple(range(len(T1),len(T1)+len(T2)))
class CP:
    def __init__(self,Q):
        Q=[x.copy() for x in Q];r=len(Q[0]);self.r=r
        for j in (0,1):
            k=np.argmax(np.abs(Q[j]),axis=1);w=Q[j][np.arange(r),k]
            Q[j]/=w[:,None];Q[2]*=w[:,None]
        self.base=Q;self.dims=[q.shape[1] for q in Q]
        self.masks=[np.ones(q.shape,dtype=bool) for q in Q]
        for j in (0,1):
            k=np.argmax(np.abs(Q[j]),axis=1);self.masks[j][np.arange(r),k]=False
        self.start=np.concatenate([q[m] for q,m in zip(Q,self.masks)])
        self.axis=np.indices(tuple(self.dims))
        self.IX=np.arange(np.prod(self.dims)).reshape(self.dims)
    def lift(self,x):
        A=[q.copy() for q in self.base];o=0
        for q,m in zip(A,self.masks):
            d=int(m.sum());q[m]=x[o:o+d];o+=d
        return A
    def fun(self,x,T):
        A=self.lift(x);return (np.einsum('ia,ib,ic->abc',*A)-T).ravel()
    def jac(self,x):
        Q=self.lift(x);J=[np.zeros((self.IX.size,self.r,n)) for n in self.dims]
        i,j,k=self.axis
        for t in range(self.r):
            a,b,c=(q[t] for q in Q)
            J[0][self.IX,t,i]=b[None,:,None]*c[None,None,:]
            J[1][self.IX,t,j]=a[:,None,None]*c[None,None,:]
            J[2][self.IX,t,k]=a[:,None,None]*b[None,:,None]
        return np.hstack([A[:,M] for A,M in zip(J,self.masks)])
    def tensor(self,x):
        return np.einsum('ia,ib,ic->abc',*self.lift(x))

S0=[list(map(int,l.split())) for l in Path('C-FMM-259-Ballard-mixed-seed-0_0_-1.txt').read_text().splitlines()]
fac=np.asarray([[q[1:],S0[S0[q[0]][0]][1:],S0[q[0]][1:]] for q in S0],dtype=np.int64)
J=json.loads(Path('C-FMM-280-Ballard-mixed-seven-uniform-candidates.json').read_text())['survivors']
for ii,Q in enumerate(J):
 if a.only is not None and ii!=a.only:continue
 S=Q['ids'];q=Q['result']
 A=fac[S]
 T0=np.einsum('ia,ib,ic->abc',A[:,0],A[:,1],A[:,2]);W=[np.linalg.svd(np.moveaxis(T0,j,0).reshape(9,81),full_matrices=False)[0][:,:d] for j,d in enumerate(q['dims'])]
 V=[A[:,i]@W[i] for i in range(3)]
 T=np.einsum('ia,ib,ic->abc',*V)
 prefer=[]
 for k in range(len(S)):
    J0=[i for i in range(len(S)) if i!=k]
    M=CP([v[J0] for v in V]);Z=np.einsum('i,j,k->ijk',*(v[k] for v in V))
    h=M.jac(M.start);d=np.linalg.lstsq(h,Z.ravel(),rcond=1e-8)[0]
    e=np.linalg.norm(h@d-Z.ravel());prefer.append((e,k,np.linalg.norm(Z)))
 for j,(tangent,k,z0) in enumerate(sorted(prefer)[:a.drops]):
    J0=[i for i in range(len(S)) if i!=k]
    Z=np.einsum('i,j,k->ijk',*(v[k] for v in V))
    Q=[v[J0]+rng.normal(size=v[J0].shape)*a.noise for v in V]
    for s in np.linspace(0,1,a.steps+1)[1:]:
        M=CP(Q);target=T-(1-s)*Z;x=M.start
        d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
        er=np.linalg.norm(M.jac(x)@d-(M.fun(x+h*d,target)-M.fun(x-h*d,target))/(2*h));assert er<1e-4,er
        v=least_squares(lambda x:M.fun(x,target),x,jac=M.jac,method='lm',max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        Q=M.lift(v.x);e=float(np.linalg.norm(M.fun(v.x,target)))
        norms=[np.linalg.norm(L,axis=1) for L in Q];g=np.prod(norms,axis=0)
        Q=[L*np.cbrt(g)[:,None]/w[:,None] for L,w in zip(Q,norms)]
        row=dict(chart=ii,ids=S,drop=S[k],tangent=float(tangent),step=float(s),residual=e,
           iterations=v.nfev,max_product_norm=float(g.max()),exact=False)
        o.append(row);print(row,flush=True)
        if s==1 and e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),
                  factors=np.stack([L@u.T for L,u in zip(Q,W)],axis=1),terms=S,residual=e,chart=ii,drop=S[k])
        F.write_text(json.dumps(dict(records=o,best=B if np.isfinite(B) else None,exact=False),indent=2))
