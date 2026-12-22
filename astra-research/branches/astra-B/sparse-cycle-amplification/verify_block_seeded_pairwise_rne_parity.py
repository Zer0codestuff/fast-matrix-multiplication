#!/usr/bin/env python3
"""Exact parity transitions and integer actual seeded-tree diagnostics."""
from collections import Counter
import json
from pathlib import Path
from math import sqrt
import numpy as np

from verify_actual_left_to_right_dot_rne import rn_store


def evenhalf(y):
    a,b=divmod(y,2)
    return a+(b and (a%2))


def phase_transition():
    tests=0
    for K in (4,8,16,32,64):
        for a,b in [(0,0),(1,1),(0,1),(1,0)]:
            hist=Counter()
            for u in range(a,K,2):
                for v in range(b,K,2):
                    y=u+v
                    z=evenhalf(y)
                    hist[(z%(K//2),2*z-y)]+=1
                    tests+=1
            if a==b:
                assert len(hist)==K//2 and {sign for (k,sign) in hist}=={0}
                assert len(set(hist.values()))==1
            else:
                assert len(hist)==K//2 and {sign for (k,sign) in hist}=={-1,1}
                assert {k%2 for k,sign in hist}=={0}
                assert len(set(hist.values()))==1
    return tests


def exact_ideal():
    rows=[]
    A=Counter({(0,0):1,(0,1):1})
    for k in range(1,8):
        B=Counter()
        for (u,p),a in A.items():
            for (v,q),b in A.items():
                if p==q:
                    B[(u+v,0)]+=a*b
                    B[(u+v,1)]+=a*b
                else:
                    B[(u+v+(1<<k),0)]+=a*b
                    B[(u+v-(1<<k),0)]+=a*b
        A=B
        D=sum(A.values())
        scale=1<<(k+1)
        assert not sum(x*n for (x,b),n in A.items())
        v=sum(x*x*n for (x,b),n in A.items())/D/scale**2
        m=sum(x**4*n for (x,b),n in A.items())/D/scale**4
        odd=sum(n for (x,b),n in A.items() if b)/D
        rows.append(dict(depth=k,distinct_states=len(A),odd=odd,variance=v,kurtosis=m/v**2))
    return rows


def replay(p,b,L,trials):
    w=b<<L
    H=1<<(p-1)
    rng=np.random.default_rng(744256+w)
    j=int(np.frexp(b*((3*H-1)/(2*H))**2)[1])-1
    D=H<<j
    states=[Counter() for _ in range(L+1)]
    mu=mu2=0.0
    anomalies=0
    for start in range(0,trials,8):
        batch=min(8,trials-start)
        A=rng.integers(H,2*H,size=(batch,1<<L,b),dtype=np.int64)
        B=rng.integers(H,2*H,size=(batch,1<<L,b),dtype=np.int64)
        W=(A*B).sum(axis=2)
        S=rn_store(W,p)
        true=W.sum(axis=1)
        for k in range(L+1):
            d=D<<k
            err= (S%d)!=0
            anomalies+=int(np.sum(err))+int(np.sum((S//d<H)|(S//d>=2*H)))
            states[k]["odd"]+=int(np.sum((S//d)%2))
            states[k]["count"]+=S.size
            if k<L:
                U=S[:,::2]+S[:,1::2]
                states[k]["ties"]+=int(np.sum((U%(2*d))==d))
                states[k]["adds"]+=U.size
                S=rn_store(U,p)
        dz=(S[:,0]-true)/(D<<L)
        mu+=float(np.sum(dz))
        mu2+=float(np.sum(dz*dz))
    v=mu2/trials-(mu/trials)**2
    return dict(p=p,base=b,L=L,w=w,trials=trials,stored_products=w*trials,
                mean=mu/trials,variance=v,binade_or_grid_anomalies=anomalies,
                odd_by_level=[c["odd"]/c["count"] for c in states],
                tie_by_level=[c["ties"]/c["adds"] for c in states if c["adds"]])


if __name__=="__main__":
    q=1-1/sqrt(2)
    V=q*(1-q)
    A1=(1-q)*V/(5-2*q)
    C=q*(V-A1)+(1-q)*A1
    kappa=(3*V*V+6*C+V)/(7*V*V)
    report=dict(exact_phase_transitions=phase_transition(),exact_ideal=exact_ideal(),
                asymptotic=dict(odd=q,variance=V,kurtosis=kappa),
                stored=[replay(15,64,6,512),replay(17,128,7,384)])
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("BLOCK-SEEDED-PAIRWISE-RNE-PARITY-LIMIT-REPLAY.json").write_text(result)
    print(result,end="")
