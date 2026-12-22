#!/usr/bin/env python3
"""Smooth proxy triage for mean pressure of known ordinary rank-48 physical formulas."""
from pathlib import Path
src=Path('scout_D801_rank48_49_global_gauge_phi.py').read_text().split('items=[]')[0]
exec(src)
from math import sqrt
rr=np.random.default_rng(20261222)
def value(x,T,eps=0):
    G=x.reshape(3,4,4)+np.identity(4)[None,:,:]
    Gi=np.linalg.inv(G)
    A,B,C=[G[j]@T[j]@Gi[(j+1)%3] for j in range(3)]
    sa=np.sum(A*A,axis=(1,2))
    sb=np.sum(B*B,axis=(1,2))
    sc=np.sum(C*C,axis=(1,2))
    W=np.sqrt(sa*sb)
    aa=np.sqrt(C*C+eps*eps*sc[:,None,None])
    l1=np.sum(aa,axis=(1,2))
    f=np.dot(W,l1)/16
    if eps==0:return f
    DA=((W*l1/sa)[:,None,None])*A
    DB=((W*l1/sb)[:,None,None])*B
    DC=W[:,None,None]*C*(1/aa + (eps*eps*np.sum(1/aa,axis=(1,2)))[:,None,None])
    M=[A,B,C];D=[DA,DB,DC]
    g=np.array([np.sum(D[j]@M[j].transpose(0,2,1) - M[(j-1)%3].transpose(0,2,1)@D[(j-1)%3],axis=0)@Gi[j].T for j in range(3)])/16
    return f,g.ravel()
basefiles=['4x4x4_48_accurate','4x4x4_48_accurate_261','4x4x4_48_accurate-Ginfinf128','4x4x4_48_201']
results=[]
best=100
for name in basefiles:
    base,k=adapt(read_sms(name))
    for rot in range(3):
        T=base[[rot,(rot+1)%3,(rot+2)%3]]
        x0=np.zeros(48)
        for rep in range(7):
            x=x0.copy()
            if rep>0:x+=rr.normal(size=48)*.06
            for eps in [.06,.01,.002,.0003,.00004]:
                o=minimize(value,x,args=(T,eps),method='L-BFGS-B',jac=True,
                           bounds=[(-.85,.85)]*48,options={'ftol':2e-13,'gtol':1e-8,'maxiter':350})
                x=o.x
            val=value(x,T)
            if val<value(x0,T):x0=x
            if val<best-1e-8:
                best=val
                print(name,rot,rep,val,flush=True)
            results.append(dict(name=name,rotate=rot,exact_scheme_orientation=k,phi_reduce_guess=float(val),g=(x.reshape(3,4,4)+np.identity(4)).tolist()))
results.sort(key=lambda t:t['phi_reduce_guess'])
Path('scout-D802-rank48-recursive-mixed-mean-noncertificate.json').write_text(json.dumps(results,indent=2)+'\n')
