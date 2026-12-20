#!/usr/bin/env python3
"""Find pressure thresholds for adaptive type-selective macro allocations."""
from argparse import ArgumentParser
from itertools import combinations
from math import prod
from pathlib import Path
import json
import numpy as np
from certify_square_cross import RECT
ROOT=Path(__file__).parent

def opts(H,kmax=3,other=False):
    data=json.loads((ROOT/'k23-boxes.json').read_text())
    W=[q for q in data if tuple(q["p"]) in ((0,0),(0,0,0)) and q["want"] in ([0,0,1],[0,1,1]) and q["k"]<=kmax]
    def a(vol,h):return sum(prod(v**z for v,z in zip(J,h))for J in vol)
    A=[]
    for q in range(3):
        q1,q2=(i for i in range(3)if i!=q)
        P=[(1,)*3]*2+[tuple(2 if i==q else 1 for i in range(3))]
        V0=[tuple(2 if i in (j,)else 1 for i in range(3))for j in (q1,q2)]
        X=[tuple(map(np.log,[a(V0,h)for h in H]))]
        if q==0 or other:
            X.append(tuple(map(np.log,[a(P,h)for h in H])))
            for K in W:
                vols=[[len(J[i])for i in range(3)]for J in K["boxes"]]
                for order in ((q,q1,q2),(q,q2,q1)):
                    U=[tuple(J[order.index(i)]for i in range(3))for J in vols]
                    X.append(tuple(np.log(a(U,h))/K["k"]for h in H))
        A.append(np.array(X))
    return A

def scout(s,r,c,e,kmax=3,other=False):
    t=e/3;alpha=(e-1)/2;beta=e-2
    H=((t,)*3,(beta,1,1),(alpha,1,alpha),(alpha,alpha,1))
    A=opts(H,kmax,other)
    P=[*np.eye(4)]
    for B in A:
        for i,j in combinations(range(len(B)),2):
            x=B[i]-B[j]
            if np.linalg.norm(x)>1e-10:P.append(x)
    cap=s**e;mx=(-1e10,None,None)
    C=[]
    for S in combinations(P,3):C.append(np.vstack((np.ones(4),*S)))
    C=np.array(C)
    J=np.abs(np.linalg.det(C))>1e-13
    Y=np.linalg.solve(C[J],np.tile(np.array([[1.],[0.],[0.],[0.]]),(sum(J),1,1)))[:,:,0]
    Y=Y[np.min(Y,axis=1)>=-1e-10]
    v0=r-12*c;e0=np.full(len(Y),float(v0));m=[]
    for B in A:
        X=Y@B.T;e0+=c*np.exp(np.min(X,axis=1));m.append(np.argmin(X,axis=1))
    k=np.argmax(e0)
    return float(e0[k]-cap),Y[k].tolist(),[int(x[k])for x in m]

if __name__=="__main__":
    a=ArgumentParser();a.add_argument("s",type=int);a.add_argument("r",type=int);a.add_argument("c",type=int)
    a.add_argument("--max",type=int,default=3);a.add_argument("--other",action='store_true');p=a.parse_args()
    l,h=2.7548,2.7554
    for _ in range(48):
        e=(l+h)/2
        if scout(p.s,p.r,p.c,e,p.max,p.other)[0]>=0:l=e
        else:h=e
    print(json.dumps(dict(s=p.s,r=p.r,c=p.c,e=h,worst=scout(p.s,p.r,p.c,h,p.max,p.other))))
