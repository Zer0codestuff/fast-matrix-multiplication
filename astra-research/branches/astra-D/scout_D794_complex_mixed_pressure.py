#!/usr/bin/env python3
"""Noncertificate scouting of complex 2x2 Frobenius-input mean and output maximum."""
from pathlib import Path
src=Path('scout_D787_output_coordinate_growth.py').read_text().split('rng=')[0]
exec(src)
from math import cos,sin,pi,exp
def gg(p,a,b,t,q):
    # Q = [[cos t, -e^{-iq} sin t], [e^{iq} sin t, cos t]]; left diagonal phases do not affect objectives.
    Q=np.array([[cos(t),-np.exp(-1j*q)*sin(t)],[np.exp(1j*q)*sin(t),cos(t)]])
    return Q@np.array([[exp(p),a+1j*b],[0,exp(-p)]])
def fc(x):
    G0=gg(*x[:5]);G1=gg(*x[5:8],0,0);G2=gg(*x[8:13])
    U=G0@u@np.linalg.inv(G1);V=G1@v@np.linalg.inv(G2);C=G2@w@np.linalg.inv(G0)
    return np.tensordot(np.linalg.norm(U,axis=(1,2))*np.linalg.norm(V,axis=(1,2)),np.abs(C).reshape(7,4),axes=1)
rng=np.random.default_rng(20261222)
out=[]
best=[(100,None),(100,None)]
for i in range(220):
    x=rng.normal(size=13)*.25
    x[[3,11]]=rng.uniform(0,pi/2,2)
    x[[4,12]]=rng.uniform(-pi,pi,2)
    if i%7==0:
        x[[2,7,10]]=0
        x[[4,12]]=0
    bounds=[(-2,2),(-3,3),(-3,3),(-pi,pi),(-7,7),(-2,2),(-3,3),(-3,3),(-2,2),(-3,3),(-3,3),(-pi,pi),(-7,7)]
    if i%2==0:
        opt=minimize(lambda x:np.mean(fc(x)),x,method='L-BFGS-B',bounds=bounds,options={'ftol':1e-14,'maxiter':250})
        val=np.mean(fc(opt.x));xx=opt.x;o=0
    else:
        opt=minimize(lambda z:z[-1],np.r_[x,max(fc(x))+.05],constraints=[dict(type='ineq',fun=lambda z:z[-1]-fc(z[:-1]))],
                     method='SLSQP',bounds=bounds+[(0,100)],options={'ftol':1e-12,'maxiter':165})
        val=max(fc(opt.x[:-1]));xx=opt.x[:-1];o=1
    if val<best[o][0]-1e-7:
        best[o]=val,xx
        print(o,i,val,fc(xx),xx,flush=True)
    out.append(dict(obj=['mean','max'][o],iter=i,value=float(val),x=xx.tolist(),outputs=fc(xx).tolist()))
Path('scout-D794-complex-mixed-pressure-noncertificate.json').write_text(json.dumps(out,indent=2)+'\n')
