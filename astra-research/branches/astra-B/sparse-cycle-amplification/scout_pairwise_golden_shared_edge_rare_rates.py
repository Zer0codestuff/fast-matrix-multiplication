#!/usr/bin/env python3
"""Exploratory only: shared-row two-output tropical rates after finite precritical FFT."""
import itertools,json
from math import log,sqrt
from pathlib import Path
import numpy as np


def RN(x):
    q,r=divmod(x,2)
    return q+(r and q&1)


def tri_native(i,H):
    a=i//2;r=i%2;d=i//4;e=i%4
    return np.where(i>=4*H,2*(d+((e>2)|((e==2)&(d&1==1)))),a+(r&(a&1)))


def tfft(P,lo,H):
    n=P.shape[0]
    pad=1<<(2*n-2).bit_length()
    f=np.fft.rfft2(P,s=(pad,pad))
    Q=np.fft.irfft2(f*f,s=(pad,pad))[:2*n-1,:2*n-1]
    sel=tri_native(2*lo+np.arange(2*n-1),H)
    k=int(sel.min())
    u=sel-k
    m=int(u.max())+1
    Q[Q<0]=0
    S=np.bincount((u[:,None]*m+u[None,:]).ravel(),weights=Q.ravel(),minlength=m*m).reshape(m,m)
    S[S<1e-17]=0
    return S/S.sum(),k


def p2_pre(H,ratio):
    I=np.arange(H,2*H,dtype=np.int64)
    R=I[:,None]*I[None,:]
    G=np.where(R<2*H*H,H,2*H)
    q,r=R//G,R%G
    V=(q+((2*r>G)|((2*r==G)&(q%2==1))))*(G//H)
    lo=int(V.min())
    size=int(V.max())-lo+1
    U=np.zeros((H,size))
    for j in range(H):
        U[j]=np.bincount(V[j]-lo,minlength=size)/H
    P=(U.T@U)/H
    w=round((H/ratio)**2)
    for j in range(w.bit_length()-1):
        P,lo=tfft(P,lo,H)
    return P,lo


def logstep(x, P):
    d=len(x)
    mask=np.array([RN(int(z)) for z in (x[:,None]+x[None,:]).ravel()]).reshape(d,d)-x[0]
    Z=np.full((d,d),-np.inf)
    for i,j in zip(*np.where(np.isfinite(P))):
        np.logaddexp.at(Z,(mask[i,:,None],mask[j,None,:]),P[i,j]+P)
    return Z


def inspect(P,lo,H,ratio):
    # Approximation: select a tiny fixed box in the final flat coordinates,
    # then ignore all FFT values smaller than a declared floor. Results do not certify rates.
    n=9
    x=np.arange(-n,n+1)
    idx=2*(x+9*H//8)-lo
    P0=np.zeros((len(x),len(x)))
    keep=((idx>=0)&(idx<P.shape[0]))
    P0[np.ix_(keep,keep)]=P[np.ix_(idx[keep],idx[keep])]
    non=np.array([i!=0 for i in x])
    ans=[]
    phi=(1+sqrt(5))/2
    for floor in [1e-12,1e-15]:
        S=P0.copy()
        S[S<floor]=0
        S/=S.sum()
        with np.errstate(divide="ignore"):
            T=np.log(S)
        for t in range(41):
            if t in [0,6,12,20,32,40]:
                p=np.logaddexp.reduce(T[non,:].ravel())
                pp=np.logaddexp.reduce(T[np.ix_(non,non)].ravel())
                ans.append(dict(t=t,floor=floor,A=-p/phi**t,A2=-pp/phi**t,ratio=pp/p))
            T=logstep(x,T)
    return dict(H=H,ratio_at_crop=ratio,discard=float(1-P0.sum()),
                spectra=ans,initial_atoms={f'{a},{b}':P0[a+n,b+n] for a,b in itertools.product([-2,-1,0,1,2],repeat=2)})


if __name__=="__main__":
    out={}
    for H in [32,64,128]:
        P,lo=p2_pre(H,1)
        out[str(H)]=inspect(P,lo,H,1)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v["spectra"][-2:] for k,v in out.items()},indent=2))
