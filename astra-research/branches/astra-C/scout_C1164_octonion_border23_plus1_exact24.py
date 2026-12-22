#!/usr/bin/env python3
"""Numerical only: exactify finite-t C1157 by one extra product, with nonlinked orbit sites."""
import argparse,json,time
from itertools import product
import numpy as np
from pathlib import Path
from verify_C1157_octonion_rational_23_self_contained import target
from scout_C1162_octonion_unlinked_tangent_compression import start, val,jac,ou,I,E,move

def calc(X,t):return val(*X)+t*t*ou(*X[1]).reshape(512)

def iac(X,t):
    z=jac(*X); u,v,w=X[1];r=u.size
    add=[np.einsum('ip,jr,kr->ijkpr',E,v,w,optimize=False),np.einsum('ir,jp,kr->ijkpr',u,E,w,optimize=False),np.einsum('ir,jr,kp->ijkpr',u,v,E,optimize=False)]
    z[:,3*r:6*r]+=t*t*np.concatenate([a.reshape(512,-1) for a in add],axis=1)
    return z

def fit(X,T,t,n):
    rr=calc(X,t)-T;err=np.linalg.norm(rr); J=iac(X,t); JJ=J@J.T
    lam=max(1e-12,.001*err); accepted=0
    for k in range(n):
        u=J.T@np.linalg.solve(JJ+lam*I,-rr)
        X2=move(X,u); vv=calc(X2,t)-T;ee=np.linalg.norm(vv)
        if ee<err and max(float(abs(z).max()) for z in X2)<100:
            lam=max(lam*.64,1e-14); X=X2;err=ee;rr=vv;accepted+=1
            if err<2e-11:break
            J=iac(X,t);JJ=J@J.T
        else:lam*=3
    ss=np.linalg.svd(J,compute_uv=False)
    return float(err),X,accepted,float(ss[-1])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--loops',type=int,default=5);a=p.parse_args()
    TT=np.array([target(i,j,k) for i,j,k in product(range(8),repeat=3)],float)
    W,V,L=start();assert np.linalg.norm(val(W,V,L)-TT)<1e-12
    out=[]; rng=np.random.default_rng(1164); best=None
    for t in (0.25,0.65,0.10,1.10):
        for trial in range(a.loops):
            X=(W,V,np.concatenate([L,(.08*t*t)**(1/3)*rng.standard_normal((3,8,1))],axis=2))
            if trial: X=tuple(z+.025*trial*rng.standard_normal(z.shape) for z in X)
            er,X,ng,sg=fit(X,TT,t,450)
            if best is None or er<best:
                best=er;np.savez(f'C-FMM-1164-WIP-BEST24.npz',W=X[0],V=X[1],L=X[2],residual=er,t=t)
            out.append(dict(t=t,trial=trial,final=er,accepted=ng,smin=sg,max_entry=max(float(abs(z).max()) for z in X)))
            Path('C-FMM-1164-WIP-BORDER23-PLUS1-EXACT24.json').write_text(json.dumps(out,indent=2)+'\n')
            print(out[-1],flush=True)
            if er<1e-10:raise SystemExit
