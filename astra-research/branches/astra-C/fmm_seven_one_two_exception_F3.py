"""Constructive pilot: seven orbits, two three-trace exceptions, F split diagonal."""
from itertools import product
from pathlib import Path
import argparse, json,math
import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--restarts',type=int,default=5)
P.add_argument('--nfev',type=int,default=160);P.add_argument('--seed',type=int,default=322)
a=P.parse_args();rng=np.random.default_rng(a.seed)
E=np.eye(9).reshape(9,3,3)
B=E[[0,4,8,1,2,3,5,6,7]]
T=np.einsum('aij,bjk,cki->abc',B,B,B)
p,q,r=np.eye(9)[:3];Y0=np.eye(6)[4:6].T;X0=np.eye(6)[[1,3]]
TT=[(h,math.sqrt(len({h,h[1:]+h[:1],h[2:]+h[:2]}))) for h in product(range(9),repeat=3)
    if h==min(h,h[1:]+h[:1],h[2:]+h[:2])]
ij=np.asarray([u for u,v in TT]);ii,jj,kk=ij.T;wt=np.asarray([v for u,v in TT])
def cyc(a,b,c):return wt*(a[ii]*b[jj]*c[kk]+a[jj]*b[kk]*c[ii]+a[kk]*b[ii]*c[jj])
def lin(b,c):
    Y=np.zeros((len(ii),6));Q=np.arange(len(ii))
    for h,i,j in ((ii,jj,kk),(jj,kk,ii),(kk,ii,jj)):
        u=h>=3;Y[Q[u],h[u]-3]+=b[i[u]]*c[j[u]]
    return Y*wt[:,None]
rhs0=T[ii,jj,kk]*wt-cyc(r,r,r)/3
def fixed(x):
    G=expm(x[:4].reshape(2,2))
    V=Y0@G;W=np.linalg.solve(G,X0)
    mu=x[4:8].reshape(2,2)
    U=x[8:32].reshape(2,2,6)
    return V,W,mu,U
def spec(x,full=False):
    V,W,mu,U=fixed(x)
    S=x[32:50].reshape(6,3);R=x[50:68].reshape(3,6);z=x[68:71]
    rhs=rhs0.copy();E0=[]
    for j,f in enumerate((p,q)):
        u,v=(np.pad(d,(3,0)) for d in U[j])
        w=-u-v
        rhs-=cyc(f+u,f+v,f+w)/3
        E0.append([f+u,f+v,f+w])
    pairs=[(np.array([*mu[i],1]),V[:,i],W[i]) for i in range(2)]
    pairs.extend((np.array([z[i],1-z[i],0]),S[:,i],R[i]) for i in range(3))
    HH=[];FF=[]
    for f,b,c in pairs:
        t=np.pad(f,(0,6));b=np.pad(b,(3,0));c=np.pad(c,(3,0))
        rhs-=cyc(t,b,c);HH.append(lin(b,c));FF.append([t,b,c])
    H=np.hstack(HH)
    Y,res,rank,s=np.linalg.lstsq(H,rhs,rcond=3e-10)
    Z=rhs-H@Y
    if full:
        F=np.asarray(FF);F[:,0,3:]=Y.reshape(5,6)
        return Z,F,np.asarray(E0),int(rank)
    return Z
O=[];F=Path(a.out);best=np.inf
for j in range(a.restarts):
    x=rng.normal(0,.35,71)
    V,W,mu,U=fixed(x)
    def h(u,v):
        w=-u-v
        return (np.outer(u,v)+np.outer(v,w)+np.outer(w,u))/3
    Q0=[T[k,3:,3:]-h(*U[k])-V@np.diag(mu[:,k])@W for k in range(2)]
    s,w,R=np.linalg.svd(Q0[0]+Q0[1])
    B0=s[:,:3]*np.sqrt(w[:3]);D0=R[:3]*np.sqrt(w[:3,None])
    Q1=np.stack([np.outer(B0[:,i],D0[i]).ravel() for i in range(3)],axis=1)
    x[32:50]=B0.ravel();x[50:68]=D0.ravel();x[68:71]=np.linalg.lstsq(Q1,Q0[0].ravel(),rcond=1e-8)[0]
    try:
        H=least_squares(spec,x,max_nfev=a.nfev,ftol=1e-10,xtol=1e-10,gtol=1e-10)
        Z,V,E0,r0=spec(H.x,True);e=float(np.linalg.norm(Z))
        z=dict(restart=j,residual=e,rank_linear=r0,iterations=int(H.nfev),max_coeff=float(max(np.max(np.abs(V)),np.max(np.abs(E0)))),exact=False)
        if e<best:
            best=e;np.savez_compressed(F.with_suffix('.best.npz'),residual=e,params=H.x,regular=V,exceptional=E0,cube=r,basis=B)
    except (ValueError,np.linalg.LinAlgError,OverflowError) as e:
        z=dict(restart=j,error=str(e))
    O.append(z);print(z,flush=True)
    F.write_text(json.dumps(dict(records=O,best=best if np.isfinite(best) else None,exact=False),indent=2))
    if best<1e-9:break
