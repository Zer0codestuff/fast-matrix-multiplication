#!/usr/bin/env python3
"""Numerical diagnostic on unwrapped Gaussian-parity comparator, not a certificate."""
from pathlib import Path
import numpy as np
import math
import json

P0=1/np.sqrt(2.)
def ndtr(x):
    return np.fromiter((.5*math.erfc(-v/math.sqrt(2)) for v in x),float,count=len(x))
def fftconvolve(x,y):
    s=len(x)+len(y)-1
    n=1<<(s-1).bit_length()
    return np.fft.irfft(np.fft.rfft(x,n)*np.fft.rfft(y,n),n)[:s]


def start(s,mu):
    R=math.ceil(8*s+abs(mu)+4)
    K=np.arange(-R,R+1,dtype=np.int64)
    A=(K-1-mu)/s;B=(K+1-mu)/s
    Q=np.where(K%2,1-P0,P0)
    # Reverse positive-tail difference to avoid 1-ulp total renormalization drift.
    mass=np.where(A>0,ndtr(-A)-ndtr(-B),ndtr(B)-ndtr(A))*Q
    t=np.exp(-A*A/2)/np.sqrt(2*np.pi);u=np.exp(-B*B/2)/np.sqrt(2*np.pi)
    # 'm' tracks deviation of exact macro from mu; its square total comes exactly from the variance.
    v=s*(t-u)*Q
    return -R,mass,v

def join(X,Y,s):
    x,p,a=X;y,q,b=Y
    R=math.ceil(9*s+10)
    conv=fftconvolve(p,q)
    md=.5*(fftconvolve(p,b)+fftconvolve(a,q))
    I=np.arange(x+y,x+y+len(conv),dtype=np.int64)
    K=np.floor_divide(I,2)+((I%2!=0)&(np.floor_divide(I,2)%2!=0))
    M=(K>=-R)&(K<=R)
    b0=np.bincount(K[M]+R,conv[M], minlength=2*R+1)
    b1=np.bincount(K[M]+R,md[M], minlength=2*R+1)
    return -R,b0,b1

def front(s,mu,D=23):
    R=start(s*2**(D/2),mu)
    for k in range(D-1,-1,-1):R=join(R,R,s*2**(k/2))
    return R

def loss(R,s,mu):
    z,p,a=R
    c=np.arange(z,z+len(p),dtype=float)-mu
    return float((c*c)@p-2*c@a+s*s)

def go(lam,mu=-.75):
    sig=math.sqrt(55)/12
    s=lam*sig/2
    reg=loss(front(s,mu),s,mu)
    outs=[]
    for r in [.125,.25,.375,.5,.625,.75,1,1.25,1.5]:
        X=front(s*2**.5,mu-r,22);Y=front(s*2**.5,mu+r,22)
        a=join(X,Y,s)
        outs.append([r,loss(a,s,mu)])
    return dict(lam=lam,regular=reg,half_shift=outs[3][1],rating=outs)

if __name__=="__main__":
    result=[go(2**(j/3)) for j in range(-12,10)]
    for v in result:print(v["lam"],v["regular"],v["half_shift"],min(v["rating"],key=lambda a:a[1]))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+"\n")
