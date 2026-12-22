#!/usr/bin/env python3
"""Try all fixed grade chambers after small exact parabolic isotopies of best F3 old near tape."""
from itertools import product
from random import Random
import numpy as np
import json,sys
p=3
rng=Random(100053)
path=sys.argv[1]if len(sys.argv)>1 else "C-FMM-1002-width4-corner-F3-adaptive-best.json"
W0=json.load(open(path)); assert W0["fit"][0]==0 and W0["h"]==0
d=(2,4,2);dims=(7,8,4)
A=sorted({10*i+j for i in range(1,3)for j in range(1,5)}-{11})
B=[10*i+j for i in range(1,5)for j in range(1,3)]
C=[10*i+j for i in range(1,3)for j in range(1,3)]
ids=(A,B,C)
IDX=list(product(*[range(i)for i in dims]))
L=np.asarray(IDX)
targets=[]; slopes=[]
for zz in IDX:
    a,b,c=(ids[i][zz[i]]for i in range(3))
    targets.append(int(a%10==b//10 and a//10==c//10 and b%10==c%10))
    slopes.append([int(a//10==2)-int(c//10==2),int(b%10==2)-int(c%10==2)]
                  +[int(a%10==k)-int(b//10==k)for k in (2,3,4)])
target_all=np.asarray(targets)
SL=np.asarray(slopes)
base=np.asarray((0,2,0,3,2))
W=np.asarray([[a,b,c,d,e]for a,b,c,d,e in product(range(-4,5),range(-4,5),range(-5,6),range(-5,6),range(-5,6))if c<=d<=e])
W=np.concatenate([W, [11*base+np.asarray(t)for t in product((-1,0,1),repeat=5)]])
Z=SL@W.T<=0
ZZ,ind=np.unique(Z.T,axis=0,return_index=True)
W=W[ind,:]
Z=ZZ.astype(np.int16)
model=[[np.asarray(a,dtype=np.int16)for a in x]for x in W0["state"]]
def tensor(S):
    arr=sum(np.einsum("i,j,k->ijk",*T)for T in S)%p
    return arr
T0=target_all.reshape(dims)
F0=(tensor(model)-T0)%p
def transform(mode,V,P,Q,R,Pi,Qi,Ri):
    if mode==0:S=(P,Qi);a,b=d[0],d[1]
    if mode==1:S=(Q,Ri);a,b=d[1],d[2]
    if mode==2:S=(R,Pi);a,b=d[2],d[0]
    M=np.zeros((a,b),dtype=np.int16)
    for i,x in zip(ids[mode],V):
        j,k=divmod(i,10)
        if mode==2:j,k=k,j
        M[j-1,k-1]=x
    new=S[0]@M@S[1]%p
    return np.asarray([new[i//10-1,i%10-1]if mode!=2 else new[i%10-1,i//10-1]for i in ids[mode]],dtype=np.int16)
gs=[]
for a,b in enumerate(d):
    for i,j,c in product(range(b),range(b),range(1,p)):
        if i==j or (a==0 and i==1 and j==0)or(a==1 and i==0 and j!=0):continue
        X=[np.eye(q,dtype=np.int16)for q in d]
        Xi=[np.eye(q,dtype=np.int16)for q in d]
        X[a][i,j]=c;Xi[a][i,j]=-c%p
        mats=[]
        for m in range(3):
            mats.append(np.asarray([transform(m,v,*X,*Xi) for v in np.eye(dims[m],dtype=np.int16)]).T)
        P,Q,R=mats
        N0=np.einsum("iu,jv,kw,uvw->ijk",P,Q,R,T0,optimize=True)%p
        assert np.array_equal(T0,N0)
        gs.append((a,i,j,c,P,Q,R))
def transformF(T,act):
    return np.einsum("iu,jv,kw,uvw->ijk",*act[4:],T,optimize=True)%p
def optimal(F):
    err=F.flatten()!=0
    z=Z[:,err].sum(axis=1)
    i=int(np.argmin(z))
    return int(z[i]),i
init=(*optimal(F0),F0,[])
print("initial best",init[0],"among",len(W),"gradings and",len(gs),"generators",flush=True)
beam=[init];best=init
seen={F0.tobytes()}
cap=int(sys.argv[2])if len(sys.argv)>2 else 350
for depth in range(1,8):
    nxt=[]
    for _,_,F,history in beam:
       for j,g in enumerate(gs):
          G=transformF(F,g);tag=G.tobytes()
          if tag in seen:continue
          seen.add(tag)
          fit,wi=optimal(G)
          item=(fit,wi,G,history+[j]);nxt.append(item)
          if (fit,np.count_nonzero(G))<(best[0],np.count_nonzero(best[2])):
             best=item
             print("depth",depth,"best",fit,"weights",W[wi].tolist(),"ghost",np.count_nonzero(G),flush=True)
          if fit==0:
             weights=W[wi].tolist()
             for q in history+[j]:
                 P,Q,R=gs[q][4:]
                 model=[[P@A%p,Q@B%p,R@C%p]for A,B,C in model]
             assert np.array_equal((tensor(model)-T0)%p,G)
             W0.update(weights=weights,fit=[0,0],state=[[a.tolist()for a in q]for q in model])
             with open("C-FMM-1005-width4-corner-F3-isotopy-witness.json","w")as f:json.dump(W0,f)
             print("FOUND parabolic isotopy",history+[j],flush=True);sys.exit()
    nxt.sort(key=lambda q:(q[0],np.count_nonzero(q[2])))
    beam=nxt[:cap]
    print("depth",depth,"seen",len(seen),"best",best[0],"best layer",beam[0][0],flush=True)
print("NO HIT IN SCOPE")
