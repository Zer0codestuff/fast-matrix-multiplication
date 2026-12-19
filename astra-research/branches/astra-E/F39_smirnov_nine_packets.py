"""Lossless short-packet criticality; finite-field minors are exact Q certificates."""
import json,sys,time
from pathlib import Path
from itertools import combinations
from random import Random
from collections import Counter
from math import comb
from flint import fmpq_mat,nmod_mat
import numpy as np
from koszul_collision_packet_bounds import koszul,P as KP
from E80_smirnov_336_exact_flip import native
B=Path(__file__).parent
P=65521
def run():
  shp,T,_=native(22);D=json.loads((B/'E99-SMIRNOV-336-ALL-DEFICIENT-THROUGH-9.json').read_text());Q=[t for t in D['all_mode_deficient_subsets']if len(t['ids'])==9];del D
  pair_ranks=[fmpq_mat([[x*y for x in t[a]for y in t[b]]for t in T]).rank()
              for a,b in combinations((1,2,3),2)]
  assert pair_ranks==[40]*3
  rng=Random(62011);Z=[np.array([t[j]for t in T],dtype=np.int64)for j in (1,2,3)]
  ZP=[W%P for W in Z];w0=np.array([t[0].numerator*pow(t[0].denominator,-1,P)%P for t in T],dtype=np.int64)
  tm=time.perf_counter();out=[];bad=[]
  def coords(X,p):
      Z0,r=nmod_mat(X.tolist(),p).rref()
      return tuple(next(j for j in range(X.shape[1])if Z0[i,j])for i in range(r))
  def coordsQ(X):
      Z0,r=fmpq_mat(X.tolist()).rref()
      return tuple(next(j for j in range(X.shape[1])if Z0[i,j])for i in range(r))
  for d,t in enumerate(Q):
    ids=t['ids'];r=len(ids)-1;spec=t['span'];G=[j for j in range(3)if spec[j]==r]
    if d%2000==0:print(d,Counter(x['status']for x in out),time.perf_counter()-tm,flush=True)
    XX=[W[ids,:]for W in Z];X=[Y%P for Y in XX]
    U0=[coords(Y,P)for Y in X];U=[Y[:,c]for Y,c in zip(X,U0,strict=True)]
    V=[Y[:,c] for Y,c in zip(XX,U0,strict=True)]
    cert=False
    for b,c in combinations(G,2):
      a=3-b-c; A,B0,C=U[a],U[b],U[c]
      if len(B0[0])!=r or len(C[0])!=r:continue
      # Check square maximal slice model directly in pivot coordinates.
      L=[(B0.T*(X[a][:,i]*w0[ids]%P)[None,:])@C%P for i in range(X[a].shape[1])]
      q0=None
      for z in range(len(L)+3):
          q=[int(j==z)for j in range(len(L))]if z<len(L)else[rng.randrange(-4,5)for _ in L]
          S=sum((w*q for w,q in zip(L,q)if q),np.zeros((r,r),dtype=np.int64))%P
          F=nmod_mat(S.tolist(),P)
          if F.det():
             q0=np.array([[int(v)for v in R]for R in F.inv().tolist()],dtype=np.int64);break
      if q0 is None:
          # Exact Cauchy-Binet test of identically singular pencil.
          zz=[]
          for j in (b,c):
             N=V[j].T;R0,r0=fmpq_mat(N.tolist()).rref();assert r0==r
             pi=[next(k for k in range(r+1) if R0[i,k]) for i in range(r)]
             v=next(k for k in range(r+1)if k not in pi)
             zz.append({v,*[k for i,k in enumerate(pi)if R0[i,v]]})
          if not zz[0]&zz[1]:
             out.append(dict(ids=ids,status='singular',modes=(a,b,c),coords=(U0[b],U0[c]),omits=[sorted(s)for s in zz]));cert=True;break
          continue
      Y=[L0@q0%P for L0 in L]
      for i,j in combinations(range(len(Y)),2):
         K=(Y[i]@Y[j]-Y[j]@Y[i])%P
         k,l0=np.unravel_index(K.argmax(),K.shape)
         if K[k,l0]:
            out.append(dict(ids=ids,status='noncommuting',modes=(a,b,c),coords=(U0[b],U0[c]),slice=q,minor=(i,j,int(k),int(l0),int(K[k,l0]))));cert=True;break
      if cert:break
    if cert:continue
    V=[XX[j][:,coordsQ(XX[j])] if len(U0[j])!=spec[j]else V[j]for j in range(3)]
    H=[t[0].numerator*pow(t[0].denominator,-1,KP)%KP for t in T]
    S=np.zeros(spec,dtype=np.int64)
    for i,w in enumerate(H[h]for h in ids):
       a,b,c=[W[i,:]for W in V]
       S=(S+w*(np.multiply.outer(np.multiply.outer(a,b)%KP,c)%KP))%KP
    for j in range(3):
       K=np.moveaxis(S,j,0);a,b,c=K.shape
       for k in range(1,a-1):
          den=comb(a-1,k)
          if min(comb(a,k)*b,comb(a,k+1)*c)<=r*den:continue
          z=nmod_mat(koszul(K,k).tolist(),KP).rank()
          if z>r*den:
             out.append(dict(ids=ids,status='Koszul',mode=j,wedge=k,minor_rank=z,factor_rank=den));cert=True;break
       if cert:break
    if not cert:bad.append(t);out.append(dict(ids=ids,status='pending'))
  J=dict(dists=Counter(x['status']for x in out),pairs=pair_ranks,total=len(Q),mod=P,certificates=out,unresolved=bad,secs=time.perf_counter()-tm)
  (B/'F39-SMIRNOV-NINE-PACKET-CENSUS.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
  print({k:v for k,v in J.items()if k not in ('certificates','unresolved')},flush=True)
if __name__=='__main__':run()
