#!/usr/bin/env python3
"""Find nonstationary child-label permutations for Frobenius-weighted output pressure."""
from pathlib import Path
src=Path('scout_D787_output_coordinate_growth.py').read_text().split('rng=')[0]
exec(src)
from itertools import product
from math import pi,log
def coeffs(x):
    G0=g(*x[:3]); G1=g(*x[3:5]); G2=g(*x[5:8])
    I0=np.linalg.inv(G0);I1=np.linalg.inv(G1);I2=np.linalg.inv(G2)
    U=G0@u@I1;V=G1@v@I2;W=G2@w@I0
    q=np.sqrt(np.sum(U*U,axis=(1,2))*np.sum(V*V,axis=(1,2)))
    return q[:,None]*np.abs(W).reshape(-1,4)
shifts=np.array([(0,)+s for s in product(range(4),repeat=6)])
qv=np.arange(4)[None,None,:]^shifts[:,:,None]
terms=np.arange(7)[None,:,None]
def ff(x):
    b=coeffs(x)
    cost=b[terms,qv].sum(axis=1).max(axis=1)
    inds=np.argsort(cost)
    return cost[inds[0]],shifts[inds[0]]
def F(x,s):return coeffs(x)[terms[0],np.arange(4)[None,:]^s[:,None]].sum(axis=0)
assert abs(ff(np.zeros(8))[0]-(2+2**.5*2))<1e-8
rng=np.random.default_rng(20261222)
opted=[]
bnd=[(-2,2),(-3,3),(-7,7),(-2,2),(-3,3),(-2,2),(-3,3),(-7,7),(0,30)]
best=(1000,None)
p=-log(3**.5/2)/2
b=np.exp(p)/2
preset=[[p,b,0,p,b,p,b,0], [p,b,0,p,b,p,b,pi/2], [0,0,0,0,0,0,0,0], [p,b,0,p,b,p,b,pi/4]]
for i in range(220):
    if i<len(preset):x=np.array(preset[i])
    elif i%3==0: x=(best[1]+rng.normal(size=8)*0.12) if best[1] is not None else rng.normal(size=8)*0.12
    else:
        x=rng.normal(size=8)*0.22
        x[[2,7]]=rng.uniform(0,6.3,2)
    val,h=ff(x)
    if i%2==0 and opted:
        h=np.array(opted[int(rng.integers(len(opted)))]['h'])
    for j in range(3):
        opt=minimize(lambda x:x[-1],np.r_[x,max(F(x,h))+.1],
                     constraints=[dict(type='ineq',fun=lambda x:x[-1]-F(x,h))],
                     method='SLSQP',bounds=bnd,options={'ftol':1e-11,'maxiter':160})
        x=opt.x[:-1]; now=max(F(x,h))
        if now<best[0]-1e-7:
            best=(now,x)
            print(i,j,now,F(x,h),x,h,flush=True)
        if np.isfinite(now):
            opted.append(dict(val=float(now),h=h.tolist(),x=x.tolist(),out=F(x,h).tolist(),plain=coeffs(x).sum(axis=0).tolist()))
        val,newh=ff(x)
        if val>=now-1e-7:break
        h=newh
opted.sort(key=lambda t:t['val'])
Path('scout-D789-nonstationary-output-pressure.json').write_text(json.dumps(opted,indent=2)+'\n')
