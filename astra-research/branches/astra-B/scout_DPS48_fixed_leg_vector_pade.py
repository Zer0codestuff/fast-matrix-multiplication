"""Common rational denominator from a full two-variable fixed-leg DPS jet."""
from pathlib import Path
from itertools import product
from flint import nmod_mat
import numpy as np
import json,time,sys

def jet(H,k):
    V=H[k]
    return {(i,j):np.asarray(R,dtype=np.int64).ravel()for i,j,R in V}
def degree(g):return sum(g)
def mats(D,limit,mode,cap):
    if mode=='total':return [(i,k-i)for k in range(cap+1)for i in range(k+1)]
    return [(i,j)for i,j in product(range(cap+1),repeat=2)if i+j<=limit]
def search(V,p,d,mode,num,den):
    inds=mats(V,d,mode,den);pos=mats(V,d,mode,num);P=set(pos)
    K=np.zeros_like(V[0,0]);X=set()
    for i,j in V:
        if (i,j)in P:continue
        L=np.column_stack([V.get((i-u,j-v),K)for u,v in inds[1:]]+[(-V[i,j])%p])
        X.update(tuple(map(int,q))for q in L if any(q))
    if not X:
        f=[1]+[0]*(len(inds)-1);return dict(denominator=[[i,j,w]for (i,j),w in zip(inds,f,strict=True)if w],rank=0,numerator_support=pos,mode=mode,caps=(num,den))
    Z,r=nmod_mat(sorted(X),p).rref();N=len(inds)
    piv=[next(j for j in range(N)if Z[i,j])for i in range(r)]
    if N-1 in piv:return None
    f=[1]+[0]*(N-1)
    for i,j in enumerate(piv):f[j+1]=int(Z[i,N-1])
    v={}
    for i,j in V:
        W=sum((w*V.get((i-a,j-b),K)for (a,b),w in zip(inds,f,strict=True)if w),K)%p
        if (i,j)not in P:assert not np.any(W)
        elif np.any(W):v[i,j]=W
    return dict(denominator=[[i,j,w]for (i,j),w in zip(inds,f,strict=True)if w],rank=r,numerator_support=[[i,j,T.tolist()]for (i,j),T in v.items()],mode=mode,caps=(num,den))

def run(p,maxdeg):
    S=json.loads(Path(f'DPS48-FIXED-LEG-TWO-FORMAL-{p}-d{maxdeg}-f2.json').read_bytes());O=[];tm=time.monotonic()
    P=[(i,j,m)for i,j in product(range(1,7),repeat=2)for m in ('total','rect')if (max(i,j)<=5 or m=='total')and(i+j<=maxdeg-2)]
    P.sort(key=lambda q:(q[0]+q[1],max(q[0],q[1]),q[2]=='rect'));P=[(0,0,'total')]+P
    for H in S:
        J=dict(fixed_leg=H['fixed_leg'],fits={})
        for k in ('C','A_or_B'):
            V=jet(H,k);found=None
            for n,m,mode in P:
                W=search(V,p,H['through'],mode,n,m)
                if W is not None:
                    found=W;break
            J['fits'][k]=found
            print(H['fixed_leg'],k,None if found is None else {a:b if a!='numerator_support'else len(b)for a,b in found.items()},time.monotonic()-tm,flush=True)
        O.append(J);Path(f'DPS48-FIXED-LEG-TWO-PADE-p{p}-d{maxdeg}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
