"""Exploratory floating-point comparisons. NumPy only."""
from itertools import combinations, islice
from math import comb
import numpy as np


def blocks(m,n):
    it = combinations(range(m),n)
    while b := list(islice(it,8000)):
        yield np.array(b)


def unit(a):
    return a / np.linalg.norm(a,axis=1,keepdims=True)


def report(name,a):
    m,n=a.shape
    p=np.zeros(1<<m)
    powers=1<<np.arange(m)
    worst=np.inf
    for b in blocks(m,n):
        z=a[b]
        p[powers[b].sum(axis=1)] = abs(np.linalg.det(z))
        worst=min(worst,np.linalg.svd(z,compute_uv=False)[:,-1].min())
    k=1
    for j in blocks(m,n-1):
        ids=powers[j].sum(axis=1)
        vals=p[ids[:,None] | powers]
        vals[vals==0]=np.inf
        k=max(k,(np.max(np.where(np.isfinite(vals),vals,0),axis=1)/np.min(vals,axis=1)).max())
    print(n,name,'%.10g %.10g %.10g %.10g'%(worst,k,p[p>0].min(),p.max()),flush=True)


def ascend(a,steps):
    m,n=a.shape
    b=np.array(list(combinations(range(m),n)))
    g=np.zeros_like(a)
    for it in range(steps):
        u,d,v=np.linalg.svd(a[b])
        if it==0 or d[:,-1].min()>best:
            best=d[:,-1].min()
            out=a
        w=(best/d[:,-1])**(1.5+it/steps*6)
        g.fill(0)
        np.add.at(g,b,w[:,None,None]*u[:,:,-1,None]*v[:,None,-1,:])
        g-=a*(g*a).sum(axis=1,keepdims=True)
        a=unit(a+best*1.2*g/np.linalg.norm(g))
    return out


if __name__=='__main__':
    for n in range(2,14):
        m=2*n-1
        x=np.arange(m)
        if m in (5,13,17):
            c=np.array([0]+[1 if i in x*x%m else -1 for i in x[1:]])[(x[:,None]-x)%m]
            d,u=np.linalg.eigh(np.eye(m)+c/np.sqrt(m))
            report('Paley',u[:,-n:]*np.sqrt(d[-n:]))
        a=unit(np.random.default_rng(20261227+n).normal(size=(m,n)))
        report('Gaussian',a)
        if n<=8:
            report('ascent',ascend(a,180))
        theta=(x[:,None]+.5)*np.pi/m
        report('Chebyshev',unit(np.cos(theta*np.arange(n))))
