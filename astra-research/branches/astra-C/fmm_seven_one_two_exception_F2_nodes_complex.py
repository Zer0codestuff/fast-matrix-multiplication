"""Constructive pilot: 7+1, 2 exceptions, diagonal regular A and Lagrange central nodes."""
from itertools import product
from pathlib import Path
import argparse, json,math
import numpy as np
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--restarts',type=int,default=5)
P.add_argument('--nfev',type=int,default=160);P.add_argument('--warm');P.add_argument('--real',action='store_true');P.add_argument('--seed',type=int,default=327)
a=P.parse_args();rng=np.random.default_rng(a.seed)
E=np.eye(9).reshape(9,3,3)
e0=np.eye(9)[0]
TT=[(h,math.sqrt(len({h,h[1:]+h[:1],h[2:]+h[:2]}))) for h in product(range(9),repeat=3)
    if h==min(h,h[1:]+h[:1],h[2:]+h[:2])]
ij=np.asarray([u for u,v in TT]);ii,jj,kk=ij.T;wt=np.asarray([v for u,v in TT])
def cyc(a,b,c):return wt*(a[ii]*b[jj]*c[kk]+a[jj]*b[kk]*c[ii]+a[kk]*b[ii]*c[jj])
def lin(b,c):
    Y=np.zeros((len(ii),8),dtype=np.result_type(b,c));Q=np.arange(len(ii))
    for h,i,j in ((ii,jj,kk),(jj,kk,ii),(kk,ii,jj)):
        u=h>=1;Y[Q[u],h[u]-1]+=b[i[u]]*c[j[u]]
    return Y*wt[:,None]
def base(x):
    t,al,be=x[:3]
    lam=np.array([-1.,t,1.],dtype=x.dtype);v=(lam-al)*(lam-be)
    if abs(v.sum())<1e-8:return
    g=(lam@v)/v.sum()
    nodes=np.array([al,be,g]);delta=np.abs(nodes[:,None]-nodes[None,:])+np.eye(3)
    if np.min(delta)<1e-7:return
    S=np.asarray([np.prod([lam-nodes[k] for k in range(3) if k!=j],axis=0)/
                  math.prod(nodes[j]-nodes[k] for k in range(3) if k!=j) for j in range(3)])
    traces=S.sum(axis=1)
    if not np.all(np.abs(traces)>1e-8):return
    n=np.cross(np.ones(3),lam);n/=np.sqrt(n@n)
    B=np.concatenate((np.array([np.eye(3),np.diag(lam),np.diag(n)]),E[[1,2,3,5,6,7]]))
    mean=np.asarray([np.einsum('tjj,j->t',B,s)/c for s,c in zip(S,traces)])
    T=np.einsum('aij,bjk,cki->abc',B,B,B)
    R=T[ii,jj,kk]*wt-traces[2]*cyc(mean[2],mean[2],mean[2])/3
    return R,B,T,traces,mean,nodes

Z0=np.zeros(9);U0=np.eye(9)[2:]
def produce(x,matrices=False):
    data=base(x)
    if data is None:raise ValueError("degenerate Lagrange nodes")
    R,B,T,tr,mean,nodes=data
    Y=x[3:31].reshape(2,2,7)
    E0=[]
    for j in range(2):
        u,v=(np.pad(y,(2,0)) for y in Y[j]);w=-u-v
        F=[mean[j]+z for z in (u,v,w)]
        E0.append(F);R-=tr[j]*cyc(*F)/3
    if not matrices:return R
    V=x[31:66].reshape(7,5);W=x[66:101].reshape(5,7)
    HH=[];FF=[]
    for aa,b in zip(V.T,W):
        aa,b=[np.pad(d,(2,0)) for d in (aa,b)]
        R-=cyc(e0,aa,b);HH.append(lin(aa,b));FF.append([e0,aa,b])
    H=np.hstack(HH)
    return R,H,np.asarray(FF,dtype=x.dtype),np.asarray(E0,dtype=x.dtype),B,tr,mean[2],nodes
def apply(x,with_jac=False,full=False):
    R,H,V,E0,B,tr,q,nodes=produce(x,True)
    U,s,Vh=np.linalg.svd(H,full_matrices=False)
    rank=int(np.sum(s>1e-10*s[0]));U=U[:,:rank];s=s[:rank];Vh=Vh[:rank]
    y=Vh.conj().T@((U.conj().T@R)/s)
    Z=R-H@y
    if full:
        V[:,0,1:]=y.reshape(5,8)
        return Z,V,E0,B,tr,q,nodes,rank
    if not with_jac:return Z
    g=np.zeros((len(R),len(x)),dtype=x.dtype);extra=g.copy()
    # Lagrange-node and diagonal basis derivatives; these do not affect H.
    for i in range(3):
        h=2e-6;u=x.copy();v=x.copy();u[i]+=h;v[i]-=h
        g[:,i]=(produce(u)-produce(v))/(2*h)
    for it in range(2):
        a,b,c=E0[it]
        for j,h in enumerate(U0):
            g[:,3+14*it+j]=(-tr[it]/3)*(cyc(h,b,c)-cyc(a,b,h))
            g[:,10+14*it+j]=(-tr[it]/3)*(cyc(a,h,c)-cyc(a,b,h))
    alpha=np.pad(y.reshape(5,8),((0,0),(1,0)))+e0[None,:]
    oo=np.zeros((40,len(x)),dtype=x.dtype)
    for j,(f,b,c) in enumerate(V):
        for k,h in enumerate(U0):
            q0=31+5*k+j;q1=66+7*j+k
            g[:,q0]=-cyc(alpha[j],h,c)
            g[:,q1]=-cyc(alpha[j],b,h)
            oo[8*j:8*(j+1),q0]=lin(h,c).conj().T@Z
            oo[8*j:8*(j+1),q1]=lin(b,h).conj().T@Z
    G=g-U@(U.conj().T@g)
    extra=U@((Vh@oo)/s[:,None])
    dr=G-extra
    di=1j*(G+extra)
    return Z,dr,di
def pack(Z):return np.r_[Z.real,Z.imag] if not a.real else Z.real
def unpack(x):return x if a.real else x[:101]+1j*x[101:]
O=[];F=Path(a.out);best=np.inf
for j in range(a.restarts):
    x=rng.normal(0,.35,101).astype(np.float64 if a.real else np.complex128)
    x[:3]=[0,-1,0]
    if a.warm and Path(a.warm).exists():
        x=np.load(a.warm)['params'].astype(np.float64 if a.real else np.complex128).copy()
    if j:x+=rng.normal(0,.02*j,101)
    if not a.real:x+=1j*rng.normal(0,.002*(j+1),101)
    y=x if a.real else np.r_[x.real,x.imag]
    cache={'x':None}
    def solve(v):
        if cache['x'] is not None and np.array_equal(v,cache['x']):return cache['z']
        try:zz=apply(unpack(v),True)
        except (ValueError,np.linalg.LinAlgError,OverflowError):zz=(np.ones(len(ii))*10, np.zeros((len(ii),101)),np.zeros((len(ii),101)))
        cache.update(x=v.copy(),z=zz)
        return zz
    def fun(v):return pack(solve(v)[0])
    def jac(v):
        Z,dr,di=solve(v)
        if a.real:return dr.real
        return np.block([[dr.real,di.real],[dr.imag,di.imag]])
    # Verify a random directional derivative near each seed.
    d=rng.normal(size=len(y));d/=np.linalg.norm(d);h=1e-6
    err=float(np.linalg.norm(jac(y)@d-(fun(y+h*d)-fun(y-h*d))/(2*h)))
    if err>1e-2: print('derivative discrepancy',j,err,flush=True)
    ans=least_squares(fun,y,jac=jac,max_nfev=a.nfev,ftol=1e-11,xtol=1e-11,gtol=1e-10)
    Z,V,E0,B,tr,q,nodes,rank=apply(unpack(ans.x),full=True);e=float(np.linalg.norm(Z))
    row=dict(restart=j,residual=e,rank_linear=rank,iters=int(ans.nfev),nodes=list(map(str,nodes)),
        directional_derivative_error=err,largest_factor=float(max(np.max(np.abs(V)),np.max(np.abs(E0)))),exact=False)
    O.append(row);print(row,flush=True)
    if e<best:
        best=e;np.savez_compressed(F.with_suffix('.best.npz'),residual=e,params=unpack(ans.x),
            regular=V,exceptional=E0,traces=tr,cube=q,basis=B)
    F.write_text(json.dumps(dict(records=O,best=best,exact=False),indent=2))
    if e<1e-9:break
