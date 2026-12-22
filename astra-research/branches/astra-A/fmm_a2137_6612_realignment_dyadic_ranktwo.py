#!/usr/bin/env python3
'''Verified rational pilot in the first operator-Schmidt-rank-two width.'''
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
from math import gcd
import json,random,time,argparse,numpy as np
from fmm_a2136_6612_odd_and_rational_parse import data8,check
from fmm_a1984_KauersWood_667_restriction import compress
from flint import fmpq as Q

def base_matrix(V,J):return np.array(V,dtype=np.int64).reshape(6,12)[:,J]

def prim(T):
    p=next((x for x in T.T if np.any(x)),None)
    if p is None:return None
    u=int(np.gcd.reduce(p));i=next(i for i,x in enumerate(p)if x);s=p//u;assert s[i]
    if np.any(T[i,:]%s[i]):return None
    t=T[i,:]//s[i];
    if not np.array_equal(np.outer(s,t),T):return None
    return tuple(map(int,s)),t

def get_masks(A,B):
    V=np.array(list(product((-1,0,1),repeat=6)),dtype=np.int64);m=len(V);Z=defaultdict(lambda:defaultdict(int));W=[0]*m;bas=0;surv=set()
    for i,(X,Y)in enumerate(zip(A,B)):
        h=1<<i
        if not np.any(X):
            bas|=h
            for u in np.flatnonzero(np.all(V@Y==0,axis=1)):W[int(u)]|=h
        else:
            y=prim(X)
            if y is None:continue
            s,t=y;surv.add(s)
            for u in np.flatnonzero(np.all(V@Y==-t,axis=1)):Z[s][int(u)]|=h
    surv.update(tuple(int(i==j)for i in range(6))for j in range(6))
    H={(bas,True):[(np.zeros(6,dtype=np.int64),np.zeros(6,dtype=np.int64))]}
    for s in sorted(surv):
        u=np.array(s,dtype=np.int64);P=Z[s];nil=V@u==0
        for i,v in enumerate(V):
            if not np.any(v):continue
            k=(P.get(i,0)|W[i],bool(nil[i]));L=H.setdefault(k,[])
            if len(L)<8:L.append((u,v))
    return H

def proj(A,B0,B1,C0,C1,P,Q):
    a,b=P;c,d=Q
    # P = a b^T, Q^T = c d^T. At least one trace zero so Φ=I−PAQ.
    P=np.outer(a,b);Qt=np.outer(c,d)
    assert np.trace(P)==0 or np.trace(Qt)==0
    R=[]
    for U,V,V1,W,W1 in zip(A,B0,B1,C0,C1):
        u=U-P.T@U@Qt;v=V+Qt@V1;w=W+P@W1
        if np.any(u) and np.any(v) and np.any(w):R.append([list(map(int,z.ravel()))for z in (u,v,w)])
    return R

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2137)
 src='FMM-A2135-Lille-6612-280-LRP.bz2';F,o,sha=data8(src);A=[np.array(t[0],dtype=np.int64).reshape(6,6)for t in F];V=[];out=[];best=999
 for I in combinations(range(6),3):
    J=I+tuple(6+i for i in I);K=tuple(i for i in range(12)if i not in J);V.append((J,K))
 for I,J in zip([(0,1,2),(0,2,4),(1,3,5)],[(3,4,5),(1,3,5),(0,2,4)]):
    v=I+tuple(i+6 for i in J);V.append((v,tuple(i for i in range(12)if i not in v)))
 for j,(J,K) in enumerate(V):
    if time.monotonic()-u>Q0.seconds:break
    B0=[base_matrix(T[1],J)for T in F];B1=[base_matrix(T[1],K)for T in F];C0=[base_matrix(T[2],J)for T in F];C1=[base_matrix(T[2],K)for T in F]
    X=get_masks(B0,B1);Y=get_masks(C0,C1);G=[]
    for x,y in product(X,Y):
        if x[1]or y[1]:G.append((len(F)-(x[0]|y[0]).bit_count(),x,y))
    G.sort();baseline=sum(bool(np.any(a)and np.any(b))for a,b in zip(B0,C0));print('split',j,'baseline',baseline,'raw min',G[0][0],'classes',len(X),len(Y),flush=True)
    out.append(dict(split=J,baseline=baseline,raw_min=G[0][0],classes=[len(X),len(Y)],out=[]))
    if G[0][0]>195:continue
    for r,x,y in G[:4]:
        if r>G[0][0]+2:break
        a=Y[y][0];b=X[x][0];T=proj(A,B0,B1,C0,C1,a,b);assert len(T)==r and check(T,(6,6,6),64)
        V0=[[[Q(v)for v in z]for z in t]for t in T]
        for h in range(3):
            V1=compress(V0,h)
            if len(V1)<len(V0):V0=V1
        nn=len(V0);H=dict(raw=r,n=nn,P=[list(map(int,x))for x in a],Qtranspose=[list(map(int,x))for x in b]);out[-1]['out'].append(H)
        assert check(V0,(6,6,6),64)
        if nn<best:
            best=nn;print('verified projected rank',nn,H,flush=True)
            Z=[[[str(x/(64 if i==2 else 1))for x in r]for i,r in enumerate(t)]for t in V0]
            with Path(f'FMM-A2137-6612-{Q0.tag}-r{nn}-verified-Q.json').open('x')as file:json.dump(dict(source=src,sha=sha,terms=Z,orientation='W ordinary output',products=nn),file,separators=(',',':'))
 print('completed',len(out),'best',best,flush=True);Path(f'FMM-A2137-6612-{Q0.tag}-ranktwo-Q-result.json').write_text(json.dumps(dict(source=src,sha=sha,best=None if best==999 else best,results=out),indent=2)+'\n')
if __name__=='__main__':main()
