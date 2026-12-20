#!/usr/bin/env python3
"""A bounded scout for a better local spectral trade on four aligned paths."""
from argparse import ArgumentParser
from itertools import product,combinations
from math import prod
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import coo_matrix
from physical_p4_moments import path,word

def subsets(A):
    m=len(A);B=[A]
    for k in range(1,min(4,m)):
        B.extend(combinations(A,k))
    if m>4:
        B.extend(combinations(A,m-1))
        if m>8:
            B.extend([A[:m//2],A[-m//2:]])
    return B

def make():
    d=4;P=path(0)
    def label(t):return tuple(map(word,zip(*(P[j]for j in t))))
    base=[(0,),(1,),(2,),(3,),(0,1),(1,2),(2,3)]
    C={label(t):i for i,t in enumerate(product(range(4),repeat=d))}
    D={};S=set()
    for Z in product(base,repeat=d):
        p=[tuple(sorted(set(V)))for V in zip(*(label(t)for t in product(*Z)))]
        for W in product(*(subsets(G)for G in p)):
            D[W]=tuple(C[x]for x in product(*W))
        if all(V in ((0,1),(2,3))for V in Z):S.add(tuple(p))
    return C,D,S

def solve(seconds):
    a,d,b=make();V=list(d);I=[];J=[]
    for j,X in enumerate(V):
        for i in d[X]:I.append(i);J.append(j)
    M=coo_matrix((np.ones(len(I)),(I,J)),shape=(len(a),len(V))).tocsc()
    u=np.ones(len(a));e=2.75507438
    t=e/3;z=(e-1)/2;be=e-2
    P=[(t,)*3,(be,1,1),(z,1,z),(z,z,1)]
    def val(W,h):return sum(prod(len(L)**q for L,q in zip(X,h))for X in W)
    base=[val(b,h)for h in P]
    print('candidate count',len(V),'base',base,flush=True)
    Q=np.array([[val([X],h)for X in V]for h in P])
    norm=Q/np.array(base)[:,None]
    T=[]
    for y in ([.1456,0,0,.8544],[.12,.01,0,.87],[0,0,1,1],[0,0,0,1]):
        R=milp(y@norm,integrality=np.ones(len(V)),bounds=Bounds(0,1),constraints=LinearConstraint(M,u,u),
           options=dict(time_limit=seconds,mip_rel_gap=0))
        U=[V[i]for i,x in enumerate(R.x)if x>.5]if R.x is not None else list(b)
        assert sorted(i for W in U for i in d[W])==list(range(len(a)))
        vals=[val(U,h)for h in P]
        W=dict(p=[0]*4,k=4,want=y,base=base,profile=vals,boxes=U,status=R.status)
        T.append(W);print(json.dumps({k:v for k,v in W.items()if k!="boxes"},sort_keys=True),flush=True)
    return T
if __name__=="__main__":
    a=ArgumentParser();a.add_argument("out",type=Path);a.add_argument("--seconds",type=float,default=10);p=a.parse_args()
    X=solve(p.seconds)
    with p.out.open("x")as z:json.dump(X,z,separators=(',',':'),sort_keys=True);z.write('\n')
