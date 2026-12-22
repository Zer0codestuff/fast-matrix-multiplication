#!/usr/bin/env python3
"""Fit invariant tetrad-plane graph coordinates, rather than eigenbasis-dependent factors."""
import numpy as np,json
from pathlib import Path
from itertools import product
from random import Random
from flint import nmod_poly
from scout_D1018_DPS48_core_stabilizer import piv,inv,get
from verify_D873_DPS48_full_tangent import mod
def main(kargs):
    p,N=kargs.prime,kargs.order
    T,E=get(p);D=8;n=16;m=n*3*D;O=np.arange(m).reshape(n,3,D)
    g=set()
    for i,a in product(range(n),range(2)):g.add(O[i,a,np.flatnonzero(T[i,a])[0]])
    v=[i for i in range(m)if i not in g];J0=[]
    for i,a,c in product(range(n),range(3),range(D)):
       h=[T[i,b] if b!=a else np.eye(D,dtype=np.int64)[c]for b in range(3)]
       J0.append(np.einsum('i,j,k->ijk',*h).reshape(-1)%p)
    J=np.stack(J0)[v].T
    X=piv(J,p);C=J[:,X];Y=piv(C.T,p);H=inv(C[Y],p)
    assert len(X)==348
    f=[i for i in range(len(v))if i not in set(X)]
    free=[v[i]for i in f];own=[v[i]for i in X]
    Z=np.zeros((4,m),np.int64);Z[:,free]=np.eye(4,dtype=np.int64)
    Z[:,own]=-(H@J[Y][:,f]).T%p
    assert not np.any((J@Z[:,v].T)%p)
    Z=Z.reshape(4,*T.shape)
    groups=np.array(json.loads(Path('scout-D1017-DPS48-core-tetrad-tangents.json').read_text())['tetrads'])-32
    fs=[];M0=[];K=[];graph=[]
    for a,S in product(range(3),groups):
       A=T[S,a,:].T
       L=piv(A.T,p);V=[i for i in range(8)if i not in L]
       AI=inv(A[L],p);G=A[V]@AI%p
       Gp=(Z[:,S,a,:][:,:,V].transpose(0,2,1)-G@Z[:,S,a,:][:,:,L].transpose(0,2,1))@AI%p
       fs.append((a,S,L,V,AI))
       M0.append(Gp.reshape(4,16))
       K.append([A[L]])
       graph.append([G])
    M0=np.stack(M0,axis=1).reshape(4,-1)
    co=piv(M0,p);assert len(co)==4;KI=inv(M0[:,co].T,p)
    def pair(A,B):return np.einsum('ti,tj->tij',A[:,0],B[:,1])
    def end(A,B):return np.einsum('tij,tk->ijk',A,B[:,2]).reshape(-1)
    rng=Random(kargs.seed);f1=np.array([rng.randrange(1,p)for i in f],np.int64)
    S=[T];P=[pair(T,T)%p]
    for h in range(1,N+1):
       a=sum((pair(S[i],S[h-i])for i in range(1,h)),np.zeros_like(P[0]))%p
       b=-(end(a,T)+sum(end(P[i],S[h-i])for i in range(1,h)));b%=p
       x=(H@b[Y])%p
       u=(C@x-b)%p
       if np.any(u):print('mixed obstruction',h,np.count_nonzero(u),flush=True);break
       t=np.zeros(m,np.int64);t[own]=x;t=t.reshape(T.shape)
       G=[]
       for j,(aa,I,L,V,AI) in enumerate(fs):
          F=t[I,aa].T
          W=F[V]-graph[j][0]@F[L]-sum(graph[j][i]@K[j][h-i]for i in range(1,h))
          G.append(W@AI%p)
       G=np.stack(G).reshape(-1)
       x=KI@((f1 if h==1 else 0)-G[co])%p
       G=(G+x@M0)%p;assert np.array_equal(G[co],f1 if h==1 else np.zeros(4,dtype=np.int64))
       t=(t+np.einsum('i,itak->tak',x,Z))%p
       S.append(t);P.append((a+pair(t,T)+pair(T,t))%p)
       for j,(aa,I,L,V,AI) in enumerate(fs):
          graph[j].append(G[j*16:j*16+16].reshape(4,4));K[j].append(t[I,aa].T[L])
       if h<=4 or h%10==0:print('order',h,flush=True)
    V=np.stack([np.stack(q).reshape(len(S),16)for q in graph],axis=1).reshape(len(S),192)
    def bm(stream):
        C=[1];B=[1];m=0;b=1
        for n,s in enumerate(stream):
            m+=1
            q=(s+sum(x*y for x,y in zip(C[1:],stream[n-1::-1])))%p if n else s%p
            if not q:continue
            R=C.copy();a=q*pow(b,-1,p)%p
            C=C+[0]*max(0,m+len(B)-len(C))
            for j,u in enumerate(B):C[j+m]=(C[j+m]-a*u)%p
            if len(C)>len(R):B=R;b=q;m=0
        return nmod_poly(C,p)
    Z0=[]
    for j,J0 in enumerate(V.T):
        D0=bm(list(map(int,J0)));R=nmod_poly(list(map(int,J0)),p);U=(R*D0).truncate(len(S))
        assert not any((U-D0*R).truncate(len(S)))
        Z0.append((U.degree(),D0.degree()))
    from collections import Counter
    count=sorted((list(z),k)for z,k in Counter(Z0).items())
    print('fit counts',count,flush=True)
    r=dict(prime=p,seed=kargs.seed,free=co,dir=f1.tolist(),core_orders=len(S)-1,
       graph_coordinates=[dict(mode=a,tetrad=G.tolist(),normalizing_rows=L,output_rows=V)for a,G,L,V,_ in fs],
       graph_coefficients=V.tolist(),bivariate_degree_estimate=count)
    f=Path(f'scout-D1026-DPS48-fixed-core-plane-series-p{p}-s{kargs.seed}.json')
    f.write_text(json.dumps(r,separators=(',',':'))+'\n')
if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('--prime',default=1009,type=int);a.add_argument('--order',default=140,type=int)
    a.add_argument('--seed',default=417735,type=int)
    main(a.parse_args())
