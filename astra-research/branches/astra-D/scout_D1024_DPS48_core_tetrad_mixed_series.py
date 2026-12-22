#!/usr/bin/env python3
"""Four-coordinate fixed-exterior Brent solution series and tetrad A-plane probes."""
from pathlib import Path
import numpy as np,json
from itertools import product
from random import Random
from scout_D1018_DPS48_core_stabilizer import piv,inv,get
from verify_D873_DPS48_full_tangent import mod
def main(kargs):
    p,N=kargs.prime,kargs.order
    T,E=get(p);D=8;n=16;m=n*3*D
    O=np.arange(m).reshape(n,3,D)
    g=set()
    for i,a in product(range(n),range(2)):
        g.add(O[i,a,np.flatnonzero(T[i,a])[0]])
    v=[i for i in range(m)if i not in g]
    J0=[]
    for i,a,c in product(range(n),range(3),range(D)):
       h=[T[i,b] if b!=a else np.eye(D,dtype=np.int64)[c]for b in range(3)]
       J0.append(np.einsum('i,j,k->ijk',*h).reshape(-1)%p)
    J=np.stack(J0)[v].T
    X=piv(J,p);C=J[:,X]
    Y=piv(C.T,p);H=inv(C[Y],p)
    assert len(X)==348
    f=[i for i in range(len(v))if i not in set(X)]
    free=[v[i]for i in f];own=[v[i]for i in X]
    group=np.array(json.loads(Path('scout-D1017-DPS48-core-tetrad-tangents.json').read_text())['tetrads'])-32
    z=[T[S,2]for S in group]
    secs=[]
    for A in z:
      L,n0=mod(A,p).nullspace();assert n0==4
      secs.append(np.array(L.entries(),np.int64).reshape(8,8)[:,:4])
    def pair(A,B):return np.einsum('ti,tj->tij',A[:,0],B[:,1])
    def end(A,B):return np.einsum('tij,tk->ijk',A,B[:,2]).reshape(-1)
    rng=Random(kargs.seed);f1=np.array([rng.randrange(1,p)for i in f],np.int64)
    S=[T];K=[pair(T,T)%p]
    ob=[];out=[]
    for h in range(1,N+1):
       a=sum((pair(S[i],S[h-i])for i in range(1,h)),np.zeros_like(K[0]))%p
       b=-(end(a,T)+sum(end(K[i],S[h-i])for i in range(1,h)))
       if h==1:b-=J[:,f]@f1
       b%=p
       y=(H@b[Y])%p
       u=(C@y-b)%p
       if np.any(u):
          print('mixed obstruction',h,np.count_nonzero(u),flush=True);break
       t=np.zeros(m,np.int64);t[own]=y
       if h==1:t[free]=f1
       t=t.reshape(T.shape)
       for i,A in enumerate(secs):
         s=t[group[i],2]@A%p
         if np.any(s) and not any(w[0]==i for w in ob):ob.append([i,h,np.argwhere(s).tolist()])
       S.append(t);K.append((a+pair(t,T)+pair(T,t))%p)
       if h<=4 or h%10==0:print('order',h,'A-plane deviations',[(w[0],w[1])for w in ob],flush=True)
    r=dict(prime=p,seed=kargs.seed,free=free,dir=f1.tolist(),core_orders=len(S)-1,A_plane_deviations=ob,
       coefficients=np.stack(S).tolist())
    f=Path(f'scout-D1024-DPS48-fixed-core-four-series-p{p}-s{kargs.seed}.json')
    f.write_text(json.dumps(r,separators=(',',':'))+'\n')
if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('--prime',default=1009,type=int);a.add_argument('--order',default=80,type=int)
    a.add_argument('--seed',default=611874,type=int)
    main(a.parse_args())
