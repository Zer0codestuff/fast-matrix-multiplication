"""Different annihilator choices in each mode after the 24 E36 substitutions."""
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from math import comb
from random import Random
import json,time,sys
import numpy as np
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
from koszul_collision_packet_bounds import koszul,P
p=Path(__file__).resolve().parent
def run(N):
 J={11,12,13,14,17,18,19,20};K=sorted(set(range(21))-J);n=len(K);E=[];F=[];H=[]
 for w,*A in abstract():
    z=[(i,j)for i,a in enumerate(A)for j in J if a[j]]
    a=np.array(A,dtype=np.int64)[:,K];a[0]*=int(w)
    if not z:E.append(a);continue
    i,j=z[0]
    if i:continue
    F.append(a[1]);H.append(a[2])
 @memo(None)
 def proj(x,y):
    K0=[F[k].tolist()for k in range(8)if x>>k&1]+[H[k].tolist()for k in range(8)if y>>k&1]
    if not K0:return np.eye(n,dtype=np.int64)
    Q,q=nmod_mat(K0,P).nullspace()
    return np.array(Q.tolist(),dtype=np.int64)[:,:q]
 best=10;rg=Random(344801);T0=time.perf_counter();C=[];seen=set();o=[(255,255,255)];cache={}
 for v in range(N):
    if v>=len(o):
        q=rg.choice((.65,.75,.85,.9,.95,1.0));o.append(tuple(sum((1<<j)for j in range(8)if rg.random()<q)for i in range(3)))
    bits=o[v]
    b=tuple((bits[(i+2)%3],255-bits[(i+1)%3])for i in range(3))
    U=[proj(*x)for x in b]
    V=[]
    for j in range(3):
      W=np.array([A[j]@U[j]%P for A in E],dtype=np.int64);_,r=nmod_mat(W.transpose().tolist(),P).rref();V.append(W[:,[i for i in range(W.shape[1])if i<r]])
      # Also include correct independent coordinate columns even for sparse leading coordinates.
      J0,r=nmod_mat(W.tolist(),P).rref();ids=[next(i for i in range(J0.ncols())if J0[j,i])for j in range(r)];V[-1]=W[:,ids]
    dims=tuple(V[j].shape[1]for j in range(3))
    sig=tuple(z.tobytes()for z in V)
    if sig in seen:continue
    seen.add(sig)
    if max(dims)>=12:
       print('native flattening bound',dims,bits,flush=True);return
    if sum(dims)<18 or max(dims)<7:continue
    T=sum((np.multiply.outer(np.multiply.outer(u,v)%P,w)%P for u,v,w in zip(*V)),np.zeros(dims,dtype=np.int64))%P
    for i in range(3):
        q=T.transpose(i,(i+1)%3,(i+2)%3);k=q.shape[0]
        if k<5:continue
        for a0 in (min(7,k),5):
            if a0%2==0:a0-=1
            r=(a0-1)//2;lim=comb(a0-1,r)
            if min(q.shape[1:])*comb(a0,r)<=best*lim:continue
            R=np.random.default_rng(v*13+i).integers(0,P,(a0,k),dtype=np.int64)
            if a0==k:R=np.eye(k,dtype=np.int64)
            W=(R@q.reshape(k,-1)%P).reshape(a0,*q.shape[1:])
            Z=koszul(W,r);y=nmod_mat(Z.tolist(),P).rank();u=(y+lim-1)//lim
            if u>best:
                best=u;C.append(dict(bits=bits,dims=dims,order=i,projection=R.tolist(),rank=y,rank1=lim,lower=u))
                (p/'E60-E36-asymmetric-annihilator-scout.json').write_text(json.dumps(C,indent=2)+'\n')
                print('new',u,y,lim,dims,bits,'elapsed',round(time.perf_counter()-T0,1),flush=True)
                if u>=12:return
 print('done',len(seen),'best',best,'sec',round(time.perf_counter()-T0,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
