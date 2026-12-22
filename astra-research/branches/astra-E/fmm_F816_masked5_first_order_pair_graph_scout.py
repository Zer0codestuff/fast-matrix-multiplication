#!/usr/bin/env python3
"""DVR graph lift scout for masked width5/r14, with fixed old dyads up to new-input shifts."""
import numpy as np
from random import Random
from itertools import product
from fractions import Fraction
from F761_integral_corner_scout import X13
import F763_integral_corner_LAURENT_JET_SCOUT as S
from F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT import mod
from F796_WIDTH8_DOUBLE13_CROSSED_FLIP import transform
import json,argparse

def put(D,k,x,p):
    y=(D.get(k,0)+x)%p
    if y:D[k]=y
    else:D.pop(k,None)

def prod(v,s,p,L=28):
    d={}
    for (i,e),x in v.items():
        for f,y in s.items():
            if e+f<=L:put(d,(i,e+f),x*y,p)
    return d

def head(F):return {i:x for (i,e),x in F.items() if not e}

def basis_old(tape,p,prec):
    P=[]
    for t in tape:
        A,B=t[:2]
        P.append({(8*(short//10-1)*2+8*(short%10-1)+2*(long//10-1)+(long%10-1),e):v
                  for (e,long,short),v in S.ppair(A,B,100,p).items()})
    Q=[c.copy() for c in P]
    G=[{(i,0):1}for i in range(len(P))]
    for j in range(len(P)):
        x=S.val(Q[j]);Q[j]=S.shifted(Q[j],-x);G[j]=S.shifted(G[j],-x)
    piv=[];totalshift=0
    for s in range(len(P)):
        q=min(head(Q[s]))
        assert q not in piv
        piv.append(q)
        f={e:x for (i,e),x in Q[s].items()if i==q}
        for j in range(s+1,len(P)):
            g={e:x for (i,e),x in Q[j].items()if i==q}
            z=prod(Q[j],f,p,prec);S.add(z,prod(Q[s],g,p,prec),-1,p)
            h=prod(G[j],f,p,prec);S.add(h,prod(G[s],g,p,prec),-1,p)
            x=S.val(z)
            if x>prec//2:raise ValueError(('insufficient precision or dependence',s,j,x,prec))
            Q[j]=S.shifted(z,-x);G[j]=S.shifted(h,-x);totalshift+=x
    for c,g in zip(Q,G):
        out={}
        for i,col in enumerate(P):
            sg={e:x for (j,e),x in g.items()if i==j}
            S.add(out,prod(col,sg,p,4),1,p)
        assert {k:v for k,v in out.items()if k[1]<=2}=={k:v for k,v in c.items()if k[1]<=2}
    H=np.array([[head(c).get(i,0)for c in Q] for i in range(32)],dtype=np.int64)
    WW=np.zeros((32,8),dtype=np.int64)
    for w,i,j in product(range(4),range(2),range(2)):
        WW[8*(2*i+j)+2*w+i,2*w+j]=1
    res=lsys(H,WW,p)
    assert res is not None
    W=res[0].copy()
    assert np.array_equal(H@W%p,WW)
    return Q,G,W,dict(totalshift=totalshift,glows=[S.val(g)for g in G],maxlen=max(map(len,G)))

def lsys(M,R,p):
    M=np.array(M,dtype=np.int64,copy=True)%p
    R=np.array(R,dtype=np.int64,copy=True)%p
    m,n=M.shape; rank=0;free=[];piv=[]
    for j in range(n):
        X=np.flatnonzero(M[rank:,j])
        if not len(X):
            free.append(j);continue
        s=rank+int(X[0])
        M[[rank,s]]=M[[s,rank]];R[[rank,s]]=R[[s,rank]]
        v=pow(int(M[rank,j]),-1,p);M[rank]*=v;M[rank]%=p;R[rank]*=v;R[rank]%=p
        d=M[:,j,None].copy();d[rank,0]=0
        M=(M-d*M[rank])%p;R=(R-d*R[rank])%p
        rank+=1;piv.append(j)
    if np.any(R[rank:]):return None
    X=np.zeros((n,R.shape[1]),dtype=np.int64);X[piv]=R[:rank]
    N=np.zeros((n,len(free)),dtype=np.int64)
    if free:
        N[free,np.arange(len(free),dtype=int)]=1
        N[piv]=-M[:rank,free]%p
    return X,N,piv

def project_short(extra,p):
    i=next((i for i,x in enumerate(extra)if x%p),None)
    M=np.eye(4,dtype=np.int64)-np.array(extra,dtype=np.int64)[:,None]*pow(int(extra[i]),-1,p)*np.eye(4,dtype=np.int64)[i]
    return np.delete(M%p,i,axis=0)

def pipe(tape,G,W,extra,p,lo,hi):
    P=project_short(extra,p); k=len(G);N=(hi-lo+1)*k
    rij=[(i,r)for i in range(k)for r in range(lo,hi+1)]
    E={}
    for h,(i,r) in enumerate(rij):
        B=tape[i][1]
        for (c,e),v in B.items():
            cq=P[:,2*(c//10-1)+(c%10-1)]
            for j,g in enumerate(G):
                for (u,n),w in g.items():
                    if u!=i or n+e+r>0:continue
                    F=E.setdefault(n+e+r,np.zeros((3,k,N),dtype=np.int64))
                    F[:,j,h]+=cq*v*w
    E={k:v%p for k,v in E.items()}
    Z=np.zeros((3,k,N),dtype=np.int64)
    E1=E.get(-1,Z);E0=E.get(0,Z)
    V1=np.array([W.T@e for e in E1])%p
    V0=np.array([W.T@e for e in E0])%p
    L=[v.reshape(3*k,N)for e,v in sorted(E.items())if e<-1]
    L.append(V1.reshape(-1,N));L0=L+[V0.reshape(-1,N)]
    return rij,E1.reshape(3*k,N),V0.reshape(-1,N),L,L0

def rank(A,p):
    return len(lsys(A,np.zeros((A.shape[0],0),dtype=np.int64),p)[2])

def main(p,pmin,pmax,prec,sample):
    tape=[[mod(f,p)for f in t] for t in X13]
    Q,G,W,info=basis_old(tape,p,prec);print(json.dumps(info),flush=True)
    rng=Random(816)
    palettes={}
    for old in [1,2]:
        candidates=[]
        for i in range(4):
            E=[0]*4;E[i]=1;candidates.append(E)
        for e in (1,2,3,p-1):
            candidates.append([1,e,0,0]);candidates.append([0,0,1,e])
            candidates.append([1,0,e,0]);candidates.append([0,1,0,e])
        for extra in candidates:
            T=project_short(extra,p)
            u=T[:,2*(old-1):2*old]
            rij,E1,V0,L,L0=pipe(tape,G,W,extra,p,pmin,pmax)
            stat=[]
            for stronger,K in enumerate([L,L0]):
                J=np.vstack(K)
                _,N,_=lsys(J,np.zeros((J.shape[0],0),dtype=np.int64),p)
                E=E1@N%p; V=V0@N%p
                if E.shape[1]==0:
                    stat.append((stronger,0,0,0));continue
                _,_,piv=lsys(E,np.zeros((E.shape[0],0),dtype=np.int64),p)
                # Retain joint directions of leading and the permitted next residual.
                _,_,piv=lsys(np.vstack([E,V]),np.zeros((E.shape[0]+V.shape[0],0),dtype=np.int64),p)
                N=N[:,piv];E=E[:,piv];V=V[:,piv]
                d=len(piv);mr=0;tries=0
                for vec in list(np.eye(d,dtype=np.int64))+[np.array([rng.randrange(p)for _ in range(d)])for i in range(sample)]:
                    A=(E@vec%p).reshape(3,-1)
                    R=(V@vec%p).reshape(3,-1)
                    z=rank(A,p);mr=max(mr,z);tries+=1
                    if not z:continue
                    if lsys(A,np.hstack([u,R]),p) is not None:
                        xx=N@vec%p
                        print(json.dumps(dict(HIT=True,old=old,extra=extra,stronger=stronger,rank=z,p=p,shifts=[(i,r,int(v))for (i,r),v in zip(rij,xx)if v])),flush=True)
                        return
                stat.append((stronger,d,mr,tries))
            print(json.dumps(dict(old=old,extra=extra,results=stat)),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('p',type=int);a.add_argument('lo',type=int);a.add_argument('hi',type=int);a.add_argument('--prec',type=int,default=30);a.add_argument('--sample',type=int,default=100)
    z=a.parse_args();main(z.p,z.lo,z.hi,z.prec,z.sample)
