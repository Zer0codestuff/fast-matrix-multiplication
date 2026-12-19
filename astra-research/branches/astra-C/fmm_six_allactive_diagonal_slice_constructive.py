"""Six orbit model with one trace-active factor, split diagonal F, and no diagonal-slice update."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=30)
P.add_argument('--nfev',type=int,default=800);P.add_argument('--seed',type=int,default=184)
P.add_argument('--no-cube',action='store_true');a=P.parse_args()
rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
pairs=[(i,j) for i,j in product(range(3),repeat=2) if i!=j]
E=np.eye(6)
mk=[]
for j in range(3):
 out=[k for k,(i,l) in enumerate(pairs) if i==j]
 inc=[pairs.index((pairs[k][1],j)) for k in out]
 mk.append((E[out].T,E[inc].T))
rot=((0,1,2),(1,2,0),(2,0,1))
I=np.array([i for i in product(range(6),repeat=3) if i==min(tuple(i[j] for j in p) for p in rot)]).T
W=np.array([np.sqrt(len(set(tuple(q[i] for i in p) for p in rot))) for q in I.T])
T=np.array([int(pairs[a][1]==pairs[b][0] and pairs[b][1]==pairs[c][0] and pairs[c][1]==pairs[a][0]) for a,b,c in I.T])*W
def make(x,save=False):
    L=[];local=[]
    for j in range(3):
        q,r=x[2*j:2*j+2];A=np.array([[1,q],[r,1]])
        d=1-q*r
        if abs(d)<1e-10:A[1,1]+=1e-10;d+=1e-10
        U=mk[j][0]@A;V=mk[j][1]@np.linalg.inv(A).T
        local.append((U,V))
        for i in range(2):
            for w in E:
                C=np.stack((w,U[:,i],V[:,i]))
                L.append(W*sum(C[p[0],I[0]]*C[p[1],I[1]]*C[p[2],I[2]] for p in rot))
    f=x[6:] if not a.no_cube else np.zeros(6)
    Z=T-f[I[0]]*f[I[1]]*f[I[2]]*W
    L=np.array(L).T
    q=np.linalg.lstsq(L,Z,rcond=1e-11)[0]
    R=Z-L@q
    if save:return R,q,np.array(local),f
    return R
for i in range(a.runs):
    z=rng.normal(scale=.5+(.1*i if i<10 else 1),size=6+(0 if a.no_cube else 6))
    if i==0:z[:6]=0
    v=least_squares(lambda x:make(x),z,max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
    z=v.x;R,q,Y,f=make(z,True);e=float(np.linalg.norm(R))
    line=dict(run=i,nfev=v.nfev,residual=e,max_linear=float(np.max(np.abs(q))),norm_f=float(np.linalg.norm(f)),
      min_basis_det=min(abs(1-z[i]*z[i+1]) for i in (0,2,4)),exact=False)
    o.append(line);print(line,flush=True)
    if e<B:
        B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=z,other_factors=q,paired_factors=Y,cube=f,residual=e)
    F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
