#!/usr/bin/env python3
"""Numerical triage only; exact inequalities/replay are separate."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import minimize
import json
from pathlib import Path
from math import cos,sin,exp

u=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]).reshape(-1,2,2)
v=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]).reshape(-1,2,2)
w=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]).reshape(-1,2,2).transpose((0,2,1))
def g(p,b,t=0):
    a=exp(p); c=cos(t);d=sin(t)
    return np.array([[c*a,c*b-d/a],[d*a,d*b+c/a]])
def calc(x):
    G0=g(*x[:3]); G1=g(*x[3:5]); G2=g(*x[5:8])
    I0=np.linalg.inv(G0);I1=np.linalg.inv(G1);I2=np.linalg.inv(G2)
    U=G0@u@I1;V=G1@v@I2;W=G2@w@I0
    q=np.sqrt(np.sum(U*U,axis=(1,2))*np.sum(V*V,axis=(1,2)))
    return np.tensordot(q,np.abs(W).reshape(-1,4),axes=1)
rng=np.random.default_rng(20261221)
N=160
best=(1000,None)
out=[]
bd=[(-2,2),(-3,3),(-7,7),(-2,2),(-3,3),(-2,2),(-3,3),(-7,7),(0,30)]
for i in range(N):
    x=0.35*rng.normal(size=8)
    x[[2,7]]=rng.uniform(0,6.3,2)
    v0=np.r_[x,max(calc(x))+.1]
    if v0[-1]>30:continue
    opt=minimize(lambda x:x[-1],v0,constraints=[dict(type='ineq',fun=lambda x:x[-1]-calc(x))],
                 method='SLSQP',bounds=bd,options={'ftol':1e-12,'maxiter':160})
    val=max(calc(opt.x))
    if val<best[0]-1e-8:
        best=(val,opt.x)
        print(i,val,calc(opt.x),opt.x[:-1],flush=True)
    if np.isfinite(val):
        out.append(dict(i=i,obj=val,x=list(opt.x),outputs=list(calc(opt.x)),converged=bool(opt.success)))
out.sort(key=lambda z:z['obj'])
Path('scout-D787-output-coordinate-growth-noncertificate.json').write_text(json.dumps(out,indent=2)+'\n')
