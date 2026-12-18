"""Find candidate p-adic first layers with one quadratic and two simple poles in atom 561."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective
from packet_18_two_high_inside_helper_screen import quotient_map

def search_rank2(T):
    sh=T.shape;R=[]
    for k in range(3):
        F=np.moveaxis(T,k,0).reshape(sh[k],-1)
        u=rank(F)
        if u>2:return [],None
        R.append(u)
    if max(R)<2:return [],max(R)
    k=next(i for i,r in enumerate(R) if r==2)
    a,b=(k+1)%3,(k+2)%3
    F=np.moveaxis(T,[k,a,b],[0,1,2]).reshape(sh[k],-1)
    W=basis(F);D=list(W.values());G=[]
    for s in projective(2):
        v=mat(s)@mat(D)%3;z=v.reshape(sh[a],sh[b]);R0=np.flatnonzero(z)
        assert len(R0)
        x,y=divmod(int(R0[0]),sh[b])
        if not np.all(np.outer(z[:,y],z[x,:])*z[x,y]%3==z):continue
        G.append((v,z[:,y],z[x,:]*z[x,y]%3))
    out=[]
    for P in combinations(G,2):
        X=[r[0] for r in P]
        W=mat([coordinates(r,X) for r in F]).T
        V=[]
        for j,(_,A,C) in enumerate(P):
            f=[None]*3;f[k]=W[j];f[a]=A;f[b]=C
            V.append([bal(x) for x in f])
        assert not ((T-sum(tensor(t) for t in V))%3).any()
        out.append(V)
    return out,2
def main():
    Z,B,h=init();sh=Z.shape
    a,b,c=np.argwhere(Z%3)[0]
    w=int(Z[a,b,c])%3
    R0=list(map(bal,[Z[:,b,c]%3,Z[a,:,c]*w%3,Z[a,b,:]*w%3]))
    assert not ((Z-tensor(R0))%3).any()
    fixed=[int(np.flatnonzero(g)[0]) for g in R0[:2]]
    lay=[(k,i) for k,d in enumerate(sh) for i in range(d) if k==2 or i!=fixed[k]]
    H=(Z-tensor(R0))//3%3
    D=[]
    for k,i in lay:
        G=[v.copy() for v in R0];G[k]=np.eye(sh[k],dtype=np.int64)[i]
        D.append(tensor(G))
    D=np.array(D,dtype=np.int64).reshape(len(lay),-1)
    O=[];C=Counter();T=[]
    for v in product(range(3),repeat=len(lay)):
        K=(H.ravel()-np.array(v,dtype=np.int64)@D)%3
        W,rr=search_rank2(K.reshape(sh))
        if not W:
            C[str(rr)]+=1
            if rr==1:print('rank1 projected',v,flush=True)
            continue
        X=[a.copy() for a in R0]
        for (k,i),w in zip(lay,bal(v)):X[k][i]+=3*w
        B0=(Z-tensor(X))
        assert not (B0%3).any()
        R=B0//3
        O.append(dict(lift=v,high_factorization=[list(map(int,r)) for r in X],simple_residues=[[[[int(a) for a in r] for r in pair] for pair in S] for S in W],target_remainder=R.tolist()))
        C['passes_rank2']+=1
    print(dict(C),flush=True)
    Path('packet_561_profile211_result.json').write_text(json.dumps(dict(sha=h,shape=sh,labels=lay,stats=dict(C),cases=O),indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
