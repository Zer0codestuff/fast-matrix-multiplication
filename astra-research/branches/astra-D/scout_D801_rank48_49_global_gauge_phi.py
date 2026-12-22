#!/usr/bin/env python3
"""Numerical shape triage for known exact schemes, not a certificate."""
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from fractions import Fraction as F
import gzip
import json

root=Path('../astra-F/rank48-public')
def sms(f):
    r=[l.strip() for l in f.read_text().splitlines() if l.strip() and not l.startswith('#')]
    m,n=map(int,r[0].split()[:2])
    M=np.zeros((m,n),dtype=float)
    for x in r[1:]:
        u,v,w=x.split()
        i,j=int(u),int(v)
        if i and j:M[i-1,j-1]=float(F(w))
    return M
def read_sms(stem):
    t=[sms(root/f'{stem}_{c}.sms') for c in 'LRP']
    t[2]=t[2].T
    return np.array([a.reshape(-1,4,4) for a in t])
def readFMMQ(f):
    rows=gzip.open(f,'rt').read().splitlines()
    fmt=rows[0].split()
    if fmt[:4]!=['FMMQ1','4','4','4']:return None
    r=int(fmt[-1])
    U=np.zeros((3,r,4,4))
    for j,row in enumerate(rows[1:]):
        c=list(map(int,row.split()))
        w=float(F(c[0],c[1]));p=2
        for k in range(3):
            n=c[p];p+=1
            for ix,a in zip(c[p:p+2*n:2],c[p+1:p+2*n:2]):U[k,j,ix//4,ix%4]=a*(w if k==2 else 1)
            p+=2*n
        assert p==len(c)
    return U
def check(T):
    C=np.einsum('ta,tb,tc->abc',*(x.reshape(-1,16) for x in T))
    nz=np.array([[[int(ij%4==jk//4 and ij//4==ik//4 and jk%4==ik%4) for ik in range(16)] for jk in range(16)] for ij in range(16)])
    return np.max(np.abs(C-nz))<1e-10
def normalize(T):
    S=T.copy()
    for j in range(3):
        q=S[j]
        if check(np.concatenate([S[:j],np.transpose(q,(0,2,1))[None,:],S[j+1:]])):
            return None
    return T
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def de(x):
    gg=[]
    for q in x.reshape((3,9)):
        M=np.diag(np.exp(np.r_[q[:3],-q[:3].sum()]))
        for (i,j),v in zip(pairs,q[3:]):M[i,j]=v
        gg.append(M)
    return np.array(gg)
def V(x,T):
    G=de(x)
    Gi=np.linalg.inv(G)
    raw=[G[j]@T[j]@Gi[(j+1)%3] for j in range(3)]
    nr=[np.sum(z*z,axis=(1,2)) for z in raw]
    phi=np.sum(nr[0]*nr[1]*nr[2])
    left=[np.tensordot(nr[(j+1)%3]*nr[(j+2)%3],raw[j]@np.transpose(raw[j],(0,2,1)),axes=1) for j in range(3)]
    right=[np.tensordot(nr[(j+1)%3]*nr[(j+2)%3],np.transpose(raw[j],(0,2,1))@raw[j],axes=1) for j in range(3)]
    d=2*(np.array(left)-np.array(right)[[2,0,1]])@Gi.transpose(0,2,1)
    g=[]
    for j in range(3):
        d0=np.diag(d[j])*np.diag(G[j])
        g.extend(d0[:3]-d0[3])
        g.extend(d[j,a,b] for a,b in pairs)
    return np.log(phi),np.array(g)/phi
def adapt(raw):
    for k in range(8):
        T=np.array([a.transpose((0,2,1)) if (k>>j)&1 else a for j,a in enumerate(raw)])
        if check(T):
            T[2]=T[2].transpose((0,2,1)) # trace cycling for physical gauge
            return T,k
    return None,None
items=[]
for f in root.glob('*_L.sms'):
    stem=f.name[:-6]
    if '-ALT' in stem or '-CoB' in stem:continue
    try:T,k=adapt(read_sms(stem))
    except Exception:continue
    if T is not None:items.append((stem,T,k))
for f in root.glob('*FMMQ1.txt.gz'):
    T,k=adapt(readFMMQ(f))
    if T is not None:items.append((f.name,T,k))

ret=[]
for name,T,k in sorted(items,key=lambda z:V(np.zeros(27),z[1])[0]):
    va=np.exp(V(np.zeros(27),T)[0])
    opt=minimize(V,np.zeros(27),args=(T,),method='L-BFGS-B',jac=True,
                 bounds=[(-5,5)]*27,options={'ftol':1e-13,'gtol':1e-10,'maxiter':600})
    val=np.exp(opt.fun)
    rr=dict(name=name,rank=T.shape[1],orientation=k,start_phi=float(va),balanced_phi=float(val),first_order_norm=float(np.linalg.norm(opt.jac)),
            gauges=de(opt.x).tolist(),success=bool(opt.success))
    ret.append(rr)
    print(name,T.shape[1],va,val,rr['first_order_norm'],flush=True)
ret.sort(key=lambda z:z['balanced_phi'])
Path('scout-D801-rank48-49-global-gauge-phi-noncertificate.json').write_text(json.dumps(ret,indent=2)+'\n')
