#!/usr/bin/env python3
"""Exact-cover search of physical Cartesian packets in tensor powers of P4."""
from argparse import ArgumentParser
from collections import defaultdict, Counter
from itertools import product,combinations,combinations_with_replacement
from math import prod
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import coo_matrix

def word(bits):
    v=0
    for b in bits:v=2*v+b
    return v
def path(q):
    p=[0]*3
    x=[tuple(p)]
    ends=[i for i in range(3)if i!=q]
    for j in (ends[0],q,ends[1]):
        p[j]=1;x.append(tuple(p))
    return x
def subsets(A):
    return [V for i in range(1,len(A)+1)for V in combinations(A,i)]
def incidence(p):
    Pi=[path(q)for q in p]
    def label(t):return tuple(map(word,zip(*(P[j]for P,j in zip(Pi,t)))))
    words={label(t):i for i,t in enumerate(product(range(4),repeat=len(p)))}
    base=[(0,),(1,),(2,),(3,),(0,1),(1,2),(2,3)]
    d={}
    S={}
    for W in product(base,repeat=len(p)):
        U=[tuple(sorted(set(V)))for V in zip(*(label(t)for t in product(*W)))]
        for V in product(*(subsets(G)for G in U)):
            d[V]=tuple(sorted(words[y]for y in product(*V)))
        if all(V in ((0,1),(2,3))for V in W):S[tuple(U)]=tuple(sorted(words[y]for y in product(*U)))
    return words,d,S
def main():
    a=ArgumentParser();a.add_argument("out",type=Path);a.add_argument("--limit",type=int,default=3)
    a.add_argument("--seconds",type=float,default=12);a.add_argument("--e",type=float,default=2.75508300705568)
    o=a.parse_args();alpha=(o.e-1)/2;Q=(1,alpha,alpha);tests=[]
    for k in range(2,o.limit+1):
        for p in combinations_with_replacement(range(3),k):
            if tuple(Counter(p).values())!=tuple(sorted(Counter(p).values(),reverse=True)) or p[0]!=0 or max(p)!=len(set(p))-1:continue
            X,C,S=incidence(p)
            prof=lambda U:[sum(prod(len(V[j])**(1 if i==j else alpha)for j in range(3))for V in U)for i in range(3)]
            V=list(C);base=prof(S)
            c0=[];c1=[]
            for j,Y in enumerate(V):
                for i in C[Y]:c0.append(i);c1.append(j)
            M=coo_matrix((np.ones(len(c0)),(c0,c1)),shape=(len(X),len(C))).tocsc()
            u=np.ones(len(X))
            P=np.array([[prod(len(V0[j])**(1 if i==j else alpha)for j in range(3))for V0 in V]for i in range(3)])
            for want in ([1,1,1],[0,0,1],[0,1,1]):
                cost=np.array(want)@P
                R=milp(cost,integrality=np.ones(len(V)),bounds=Bounds(0,1),constraints=LinearConstraint(M,u,u),
                       options=dict(time_limit=o.seconds,mip_rel_gap=0))
                T=[V[i]for i,x in enumerate(R.x)if x>.5]if R.x is not None else list(S)
                assert sorted(i for Y in T for i in C[Y])==list(range(len(X)))
                P0=prof(T)
                delta=[a-b for a,b in zip(P0,base)]
                W=dict(k=k,p=p,eligible=len(C),want=want,base=base,profile=P0,delta=delta,
                       total=sum(a*b for a,b in zip(delta,want)),gap=None if R.x is None else R.mip_gap,boxes=T)
                tests.append(W);print(json.dumps({k:v for k,v in W.items()if k!="boxes"},sort_keys=True),flush=True)
    with o.out.open("x")as f:json.dump(tests,f,separators=(',',':'),sort_keys=True);f.write('\n')
if __name__=="__main__":main()
