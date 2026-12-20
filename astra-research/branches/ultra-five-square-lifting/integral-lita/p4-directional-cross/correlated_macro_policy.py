#!/usr/bin/env python3
"""Find exact-certifiable correlated macro packet menus by column generation."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product,combinations_with_replacement
from math import prod,factorial
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp,linprog
from scipy.sparse import coo_matrix
from physical_p4_moments import incidence

# A singleton is encoded as 3, not as a physical P4 center.
def mult(T,c,U):
    return prod(c if j<3 else U for j in T)*factorial(len(T))//prod(factorial(k)for k in Counter(T).values())

@lru_cache(None)
def prep(T):
    C=tuple(j for j in T if j<3)
    if not C:return ([( (0,),)*3],np.zeros((1,1)),[[0]],(0,),[(1,1,1)])
    D,E,B=incidence(C)
    V=list(E);i0={v:i for i,v in enumerate(V)}
    S=tuple(sorted(i0[v]for v in B));dims=[tuple(map(len,v))for v in V]
    R=[];J=[]
    for j,X in enumerate(V):
        for i in E[X]:R.append(i);J.append(j)
    M=coo_matrix((np.ones(len(R)),(R,J)),shape=(len(D),len(V))).tocsc()
    return V,M,np.ones(len(D)),S,dims

def terms(T,H):
    V,M,u,S,L=prep(T)
    P0=np.array([[prod(l**h for l,h in zip(D,X))for D in L]for X in H])
    B=P0[:,list(S)].sum(axis=1)
    return P0,B

def exact_cover(T,w,sec):
    V,M,u,S,L=prep(T)
    if all(j==3 for j in T):return S
    R=milp(w,integrality=np.ones(len(V)),bounds=Bounds(0,1),
            constraints=LinearConstraint(M,u,u),options=dict(time_limit=sec,mip_rel_gap=0))
    if R.x is None:return S
    A=tuple(i for i,x in enumerate(R.x)if x>.5)
    assert np.all(M[:,list(A)].sum(axis=1).A[:,0]==u)
    return A

def opt(s,r,c,U,k,e,sec=1.5,max_round=22):
    t=e/3;beta=e-2;alpha=(e-1)/2
    H=[(t,t,t),(beta,1,1),(alpha,1,alpha),(alpha,alpha,1)]
    f=s**(k*e)
    classic=np.array([(r-2*c*sum(2-2**h for h in F))**k-f for F in H])
    # Normalize row magnitudes to a common scale accounting for macro size.
    z=f*1e-6
    alpha0=classic/z
    T=[X for X in combinations_with_replacement(range(4),k)if any(j<3 for j in X)]
    N=np.array([mult(X,c,U)for X in T],dtype="int64")
    data=[terms(X,H)for X in T]
    J=[{prep(X)[3]}for X in T]
    # Build an active atlas from a small explicit nonnegative dual basis.
    dirs=[np.array(p)/sum(p)for p in product(range(2),repeat=4)if sum(p)]
    for h,((P,B),X)in enumerate(zip(data,T)):
        for y in dirs:J[h].add(exact_cover(X,y@P,sec))
    for z0 in range(max_round):
        X=[(i,S)for i,U0 in enumerate(J)for S in sorted(U0)]
        P=np.column_stack([N[i]*(data[i][0][:,list(S)].sum(axis=1)-data[i][1])/z for i,S in X])
        if P.ndim==1:P=P[:,None]
        C=np.zeros((len(T),len(X)+1))
        for j,(i,S) in enumerate(X):C[i,j]=1
        L=linprog(np.r_[np.zeros(len(X)),1.],A_ub=np.c_[P,-np.ones(4)],b_ub=-alpha0,
                  A_eq=C,b_eq=np.ones(len(T)),bounds=[(0,None)]*len(X)+[(None,None)],method="highs")
        assert L.success,L.message
        W=-L.ineqlin.marginals
        if L.fun<-1e-4:
            print("feasible",k,s,e,z0,L.fun,flush=True)
            out=[]
            for i,X0 in enumerate(T):
                Q=[(S,L.x[j])for j,(j0,S)in enumerate(X)if j0==i and L.x[j]>1e-10]
                n=int(N[i]);raw=[(S,int(np.floor(n*p)))for S,p in Q]
                raw[0]=(raw[0][0],raw[0][1]+n-sum(a for _,a in raw))
                Z=[]
                for S,a in raw:
                    V,M,u,base,L0=prep(X0)
                    if a>0 and S!=base:Z.append((a,[V[i]for i in S]))
                if Z:out.append((X0,Z))
            return out
        added=False
        for i,(X0,(PP,BB))in enumerate(zip(T,data)):
            Y=exact_cover(X0,W@PP,sec)
            if Y not in J[i]:
                K=min((W@PP[:,list(V)].sum(axis=1))for V in J[i])
                if W@PP[:,list(Y)].sum(axis=1)<K-1e-9:J[i].add(Y);added=True
        print("iteration",k,s,e,z0,L.fun,W.tolist(),int(sum(map(len,J))),flush=True)
        if not added:return None
    return None

if __name__=="__main__":
    a=ArgumentParser();a.add_argument("out",type=Path);a.add_argument("s",type=int);a.add_argument("r",type=int)
    a.add_argument("c",type=int);a.add_argument("e",type=float);a.add_argument("--tail",type=int,default=0)
    a.add_argument("--k",type=int,default=3);a.add_argument("--seconds",type=float,default=1.2)
    p=a.parse_args();u=p.r-12*p.c-p.tail
    R=opt(p.s,p.r,p.c,u,p.k,p.e,p.seconds)
    if R:
        with p.out.open("x")as z:json.dump(dict(s=p.s,r=p.r,c=p.c,e=str(p.e),tail=p.tail,k=p.k,replacements=R),z,separators=(',',':'),sort_keys=True);z.write('\n')
