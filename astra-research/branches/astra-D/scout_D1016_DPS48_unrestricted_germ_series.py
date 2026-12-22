#!/usr/bin/env python3
"""Unrestricted 10-coordinate local Brent lines over one good finite field (falsification only)."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations
from random import Random
from verify_D873_DPS48_full_tangent import raw,mod

def pair(A,B):return np.einsum('ti,tj->tij',A[:,0],B[:,1])
def trailer(A,B):return np.einsum('tij,tk->ijk',A,B[:,2]).reshape(-1)
def conv(S,n,p,f,s=0,e=None):
    if e is None:e=n+1
    return sum(f(S[i],S[n-i]) for i in range(s,e))%p

def main(args):
    p,N=args.prime,args.order
    T,ds,J=raw();T=T.astype(np.int64)
    A=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
    B=json.loads(Path('verify-D875-DPS48-full-exact-second-order.json').read_text())
    free=B['chart_free_tensor_coordinates'];g0=set(A['gauge_pivot_coordinates']);U=[j for j in range(2304)if j not in g0|set(free)]
    Jf=J[free].T.astype(np.int64)%p
    J=J[U].T.astype(np.int64)%p
    L,n=mod(J.T,p).rref();assert n==2153
    I=[next(i for i in range(4096)if L[j,i])for j in range(n)]
    H=mod(J[I],p).inv()
    Z=np.zeros((10,2304),np.int64)
    for k,L in enumerate(A['tangent_basis']):
      for i,w in L:Z[k,i]=w
    F0=int(np.prod(ds))%p
    F=np.array([[i,a,j,b]for i,a,j,b in [(i,(a-1)%3,j,a)for a,i,j in product(range(3),range(32),range(32))] if not np.any(T[i,a].reshape(4,4)@T[j,b].reshape(4,4))],np.intp)
    assert len(F)>0;print("literal zero incidence",len(F),flush=True)
    def minor(A,B):
       X=A.reshape(32,3,4,4);Y=B.reshape(32,3,4,4)
       return X[:,:,:,None,:,None]*Y[:,:,None,:,None,:]-X[:,:,:,None,None,:]*Y[:,:,None,:,:,None]
    def incidence(A,B):
       X=A.reshape(32,3,4,4);Y=B.reshape(32,3,4,4)
       return X[F[:,0],F[:,1]]@Y[F[:,2],F[:,3]]
    def tracegen(A,B):return np.einsum('tij,tjk->tik',A[:,0].reshape(-1,4,4),B[:,1].reshape(-1,4,4))
    def trace(A,B):return np.einsum('tij,tji->t',A,B[:,2].reshape(-1,4,4))
    # Repeated image lines and row lines, even when complete matrices differ.
    Rg=[]
    ix,jx=map(np.array,zip(*combinations(range(4),2)))
    def cert(X,Y):
       return X[...,ix,:][...,None]*Y[...,jx,:][...,None,:]-X[...,jx,:][...,None]*Y[...,ix,:][...,None,:]
    for axis in (0,1):
       C=T[:32].reshape(32,3,4,4);C=C.swapaxes(-1,-2) if axis else C
       Rg.append(np.array([(i,j,a)for i,j in combinations(range(32),2)for a in range(3)
                            if not np.any(cert(C[i,a],C[j,a]))],np.intp).reshape(-1,3))
    def repeat(A,B,axis):
       R=Rg[axis];X=A.reshape(32,3,4,4)[R[:,0],R[:,2]];Y=B.reshape(32,3,4,4)[R[:,1],R[:,2]]
       if axis:X=X.swapaxes(-1,-2);Y=Y.swapaxes(-1,-2)
       return cert(X,Y)
    rng=Random(args.seed)
    stats=[]
    for run in range(args.trials):
      v=np.array([rng.randint(-10,10)for i in range(10)],np.int64)
      X=(v@Z).reshape(48,3,16)%p
      assert not np.any((trailer(pair(X,T),T)+trailer(pair(T,X),T)+trailer(pair(T,T),X))%p)
      S=[T%p];P=[pair(S[0],S[0])%p];G=[tracegen(S[0][:32],S[0][:32])%p]
      assert np.all(trace(G[0],T[:32])%p==F0)
      hits={};max_sol=0
      for n in range(1,N+1):
         Q=conv(S,n,p,pair,1,n) if n>1 else np.zeros_like(P[0])
         rhs=(-(trailer(Q,S[0])+sum(trailer(P[i],S[n-i])for i in range(1,n))))%p
         if n==1:
            l=X.reshape(-1)[U];rhs=(-Jf@X.reshape(-1)[free])%p
         else:l=np.array((H*mod(rhs[I].reshape(-1,1),p)).entries(),np.int64)
         delta=(J@l-rhs)%p
         if np.any(delta):
            hits['unrestricted_obstruction']=[n,np.argwhere(delta)[0].tolist()]
            print(run,'obstruction',hits['unrestricted_obstruction'],flush=True);break
         if n==1:Y=X
         else:
            Y=np.zeros(2304,np.int64);Y[U]=l;Y=Y.reshape(T.shape)
         S.append(Y);P.append((Q+pair(S[0],Y)+pair(Y,S[0]))%p)
         G.append(conv([s[:32]for s in S],n,p,tracegen))
         for k,f in [('exterior_2x2',minor),('exterior_incidence',incidence),('exterior_image_repeats',lambda a,b:repeat(a,b,0)),('exterior_row_repeats',lambda a,b:repeat(a,b,1))]:
            if k not in hits:
               V=conv([s[:32]for s in S],n,p,f)
               if np.any(V):hits[k]=[n,np.argwhere(V)[0].tolist()]
         if 'exterior_trace' not in hits:
            W=sum(trace(G[i],S[n-i][:32])for i in range(n+1))%p
            if np.any(W):hits['exterior_trace']=[n,np.argwhere(W)[0].tolist()]
         if n<=4 or n%10==0:print(run,n,hits,flush=True)
         max_sol=n
      stats.append(dict(direction=v.tolist(),max_sol=max_sol,first_hit=hits))
    q=dict(prime=p,seed=args.seed,order_requested=N,incidence_zero_pairs=len(F),repeated_image_row_lines=list(map(len,Rg)),trials=stats,rref_rows=I)
    f=f'scout-D1016-DPS48-unrestricted-germ-p{p}-s{args.seed}.json';Path(f).write_text(json.dumps(q,indent=2)+'\n')
    print(f,flush=True)
if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('--prime',default=1009,type=int);a.add_argument('--order',default=80,type=int)
    a.add_argument('--trials',default=1,type=int);a.add_argument('--seed',default=131874,type=int)
    main(a.parse_args())
