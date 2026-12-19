"""Constructive pilot: 7+1, 2 exceptions, diagonal regular A and Lagrange central nodes."""
from itertools import product
from pathlib import Path
import argparse, json,math
import numpy as np
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--restarts',type=int,default=5)
P.add_argument('--nfev',type=int,default=160);P.add_argument('--seed',type=int,default=327)
a=P.parse_args();rng=np.random.default_rng(a.seed)
E=np.eye(9).reshape(9,3,3)
e0=np.eye(9)[0]
TT=[(h,math.sqrt(len({h,h[1:]+h[:1],h[2:]+h[:2]}))) for h in product(range(9),repeat=3)
    if h==min(h,h[1:]+h[:1],h[2:]+h[:2])]
ij=np.asarray([u for u,v in TT]);ii,jj,kk=ij.T;wt=np.asarray([v for u,v in TT])
def cyc(a,b,c):return wt*(a[ii]*b[jj]*c[kk]+a[jj]*b[kk]*c[ii]+a[kk]*b[ii]*c[jj])
def lin(b,c):
    Y=np.zeros((len(ii),8));Q=np.arange(len(ii))
    for h,i,j in ((ii,jj,kk),(jj,kk,ii),(kk,ii,jj)):
        u=h>=1;Y[Q[u],h[u]-1]+=b[i[u]]*c[j[u]]
    return Y*wt[:,None]
def base(x):
    t,al,be=x[:3]
    lam=np.array([-1.,t,1.]);v=(lam-al)*(lam-be)
    if abs(v.sum())<1e-8:return
    g=(lam@v)/v.sum()
    nodes=np.array([al,be,g]);delta=np.abs(nodes[:,None]-nodes[None,:])+np.eye(3)
    if np.min(delta)<1e-7:return
    S=np.asarray([np.prod([lam-nodes[k] for k in range(3) if k!=j],axis=0)/
                  math.prod(nodes[j]-nodes[k] for k in range(3) if k!=j) for j in range(3)])
    traces=S.sum(axis=1)
    if not np.all(np.abs(traces)>1e-8):return
    n=np.cross(np.ones(3),lam);n/=np.linalg.norm(n)
    B=np.concatenate((np.array([np.eye(3),np.diag(lam),np.diag(n)]),E[[1,2,3,5,6,7]]))
    mean=np.asarray([np.einsum('tjj,j->t',B,s)/c for s,c in zip(S,traces)])
    T=np.einsum('aij,bjk,cki->abc',B,B,B)
    R=T[ii,jj,kk]*wt-traces[2]*cyc(mean[2],mean[2],mean[2])/3
    return R,B,T,traces,mean,nodes
def fun(x,full=False):
    data=base(x)
    if data is None:return np.ones(len(ii))*10
    R,B,T,tr,mean,nodes=data
    Y=x[3:31].reshape(2,2,7)
    E0=[]
    for j in range(2):
        u,v=(np.pad(y,(2,0)) for y in Y[j]);w=-u-v
        F=[mean[j]+z for z in (u,v,w)]
        E0.append(F);R-=tr[j]*cyc(*F)/3
    V=x[31:66].reshape(7,5);W=x[66:101].reshape(5,7)
    HH=[];FF=[]
    for a,b in zip(V.T,W):
        a,b=[np.pad(d,(2,0)) for d in (a,b)]
        R-=cyc(e0,a,b);HH.append(lin(a,b));FF.append([e0,a,b])
    H=np.hstack(HH);Y,res,rank,s=np.linalg.lstsq(H,R,rcond=2e-10)
    Z=R-H@Y
    if full:
        F=np.asarray(FF);F[:,0,1:]=Y.reshape(5,8)
        return Z,F,np.asarray(E0),int(rank),B,tr,mean[2],nodes
    return Z
O=[];F=Path(a.out);best=np.inf
for j in range(a.restarts):
    x=rng.normal(0,.27,101)
    x[:3]=[rng.uniform(-.45,.45),-1,rng.uniform(-.2,.2)]
    if j==0 and Path('C-FMM-322-two-exceptions-F3-constructive-pilot.best.npz').exists():
        S=np.load('C-FMM-322-two-exceptions-F3-constructive-pilot.best.npz')
        x[:3]=[0,-1,0];x[3:31]=np.pad(S['exceptional'][:,:2,3:],((0,0),(0,0),(1,0))).ravel()
        U=S['regular'].copy();ss=U[:,0,:3].sum(axis=1)
        if np.all(np.abs(ss)>1e-5):
            x[31:66]=np.pad(U[:,1,3:]*ss[:,None],((0,0),(1,0))).T.ravel()
            x[66:101]=np.pad(U[:,2,3:],((0,0),(1,0))).ravel()
    ll=np.full(101,-np.inf);hh=-ll;ll[0]=-.99;hh[0]=.99
    try:
        H=least_squares(fun,x,max_nfev=a.nfev,bounds=(ll,hh),ftol=1e-10,xtol=1e-10,gtol=1e-10)
        Z,V,E0,r0,B,tr,q,nd=fun(H.x,True);e=float(np.linalg.norm(Z))
        z=dict(restart=j,residual=e,rank_linear=r0,iterations=int(H.nfev),nodes=list(nd),
               coefficient_cube=float(tr[2]),max_coeff=float(max(np.max(np.abs(V)),np.max(np.abs(E0)))),exact=False)
        if e<best:
            best=e;np.savez_compressed(F.with_suffix('.best.npz'),residual=e,params=H.x,
                regular=V,exceptional=E0,traces=tr,cube=q,basis=B)
    except (ValueError,np.linalg.LinAlgError,OverflowError,TypeError) as e:
        z=dict(restart=j,error=str(e))
    O.append(z);print(z,flush=True)
    F.write_text(json.dumps(dict(records=O,best=best if np.isfinite(best) else None,exact=False),indent=2))
    if best<1e-9:break
