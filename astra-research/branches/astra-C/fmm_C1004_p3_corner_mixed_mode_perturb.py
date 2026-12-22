#!/usr/bin/env python3
"""Exact mixed-mode linear subspace repair, all 3 choices per near-state gate."""
import json,sys,itertools
from collections import Counter
p=3
path=sys.argv[1]if len(sys.argv)>1 else "C-FMM-1002-width4-corner-F3-adaptive-best.json"
W=json.load(open(path))
R,T,s2,s3,s4=W["weights"]
assert W["h"]==0
r=[0,R];s=[0,s2,s3,s4];t=[0,T]
wa={10*i+k:r[i-1]+s[k-1]for i in(1,2)for k in range(1,5)if(i,k)!=(1,1)}
wb={10*k+j:-s[k-1]+t[j-1]for k in range(1,5)for j in(1,2)}
wc={10*i+j:-r[i-1]-t[j-1]for i in(1,2)for j in(1,2)}
ids=[sorted(x)for x in(wa,wb,wc)]
X=W["state"]
n=len(X)
keys=[q for q in itertools.product(*ids)if wa[q[0]]+wb[q[1]]+wc[q[2]]<=0]
K={k:1<<i for i,k in enumerate(keys)}
mask=(1<<len(keys))-1
def mul_f(q):
    return int(q[0]%10==q[1]//10 and q[0]//10==q[2]//10 and q[1]%10==q[2]%10)
def add(a,b):
    a0,a1=a;b0,b1=b;an=(a0|a1)^mask;bn=(b0|b1)^mask
    return ((a0&bn)|(a1&b1)|(an&b0),(a1&bn)|(a0&b0)|(an&b1))
def neg(a):return a[::-1]
def enc(Q):
    a=b=0
    for i,x in enumerate(Q):
        if x%3==1:a|=1<<i
        if x%3==2:b|=1<<i
    return a,b
def term(q):
    return enc([x[0]*x[1]*x[2]for a,b,c in keys for x in [(q[0][ids[0].index(a)],q[1][ids[1].index(b)],q[2][ids[2].index(c)])]])
def reduce(V,B):
    V=tuple(V)
    while any(V):
        e=(V[0]|V[1])&-(V[0]|V[1])
        W=B.get(e,None)
        if W is None:break
        V=add(V,neg(W) if V[0]&e else W)
    return V
def ins(V,B):
    V=reduce(V,B)
    if any(V):
        e=(V[0]|V[1])&-(V[0]|V[1])
        B[e]=V if V[0]&e else neg(V)
def build(B,cols):
    B=B.copy()
    for c in cols:ins(c,B)
    return B
def flat(q):return [v for k in q for v,i in k]
def cov(q):
    ans=0
    for z in flat(q):ans|=z[0]|z[1]
    return ans

def make(state):
    data=[]
    for j,T0 in enumerate(state):
        TT=[]
        for k in range(3):
            F=[]
            for i in range(len(ids[k])):
                T=[q.copy()for q in T0];T[k]=[int(l==i)for l in range(len(ids[k]))]
                v=term(T)
                if any(v):F.append((v,(j,k,i)))
            TT.append(F)
        data.append(TT)
    return data
BASE=make(X)
Tterms=[term(q)for q in X]
F=enc(mul_f(q)for q in keys)
from random import Random
rng=Random(10004)
def try_X(state,edits):
    cs=BASE.copy(); zs=Tterms.copy()
    for j in {e[0]for e in edits}:
        zs[j]=term(state[j])
        S0=state[j]
        cs[j]=[]
        for k in range(3):
            C=[]
            for i in range(len(ids[k])):
                Q=[v.copy()for v in S0];Q[k]=[int(l==i)for l in range(len(ids[k]))]
                v=term(Q)
                if any(v):C.append((v,(j,k,i)))
            cs[j].append(C)
    b=F
    for v in zs:b=add(b,neg(v))
    order=sorted(range(n),key=lambda j:-((cov(cs[j])&(b[0]|b[1])).bit_count()*300+cov(cs[j]).bit_count()))
    suffix=[[]for _ in range(n+1)]
    for h in reversed(range(n)):
        Q=build(dict(suffix[h+1]),flat(cs[order[h]]))
        suffix[h]=list(Q.items())
    cap=0
    def dfs(h,B,word):
        nonlocal cap
        cap+=1
        if cap>20000:return None
        V=reduce(b,B)
        if not any(V):return word
        if h==n:return None
        if any(reduce(V,build(B,[c for e,c in suffix[h]]))):return None
        j=order[h]
        variants=[]
        for k in range(3):
            Q=build(B,[c for c,i in cs[j][k]])
            V=reduce(b,Q)
            variants.append((int(any(V)),(V[0]|V[1]).bit_count(),-len(Q),k,Q))
        for _,_,_,k,Q in sorted(variants,key=lambda x:x[:4]):
            hit=dfs(h+1,Q,word+[k])
            if hit is not None:return hit
        return None
    ans=dfs(0,{},[])
    if ans is None:return None,cap
    cols=sum([cs[j][k]for j,k in zip(order,ans)],[])
    B={}
    cm=(1<<len(cols))-1
    def addc(a,b):
        a0,a1=a;b0,b1=b;an=(a0|a1)^cm;bn=(b0|b1)^cm
        return ((a0&bn)|(a1&b1)|(an&b0),(a1&bn)|(a0&b0)|(an&b1))
    for j,(V,c)in enumerate(cols):
        P=1<<j;Q=0
        while any(V):
            e=(V[0]|V[1])&-(V[0]|V[1])
            if e not in B:
                B[e]=(V,(P,Q))if V[0]&e else(neg(V),(Q,P))
                break
            U,C=B[e];a=bool(V[0]&e)
            V=add(V,neg(U)if a else U)
            P,Q=addc((P,Q),neg(C)if a else C)
    V=b;coef=(0,0)
    while any(V):
        e=(V[0]|V[1])&-(V[0]|V[1])
        U,C=B[e];a=bool(V[0]&e)
        V=add(V,neg(U)if a else U)
        coef=addc(coef,C if a else neg(C))
    for i,(_,loc)in enumerate(cols):
        j,k,z=loc
        state[j][k][z]=(state[j][k][z]+((coef[0]>>i)&1)+2*((coef[1]>>i)&1))%3
    ff=F
    for T in state:ff=add(ff,neg(term(T)))
    assert not any(ff)
    return state,cap

allvars=[(j,k,i,d)for j in range(n)for k in range(3)for i in range(len(ids[k]))for d in (1,2)]
def changes():
    yield []
    for S in allvars:yield [S]
    # Explore two changes within one term first, then random pairs/triples.
    for j in range(n):
        U=[q for q in allvars if q[0]==j]
        for a,b in itertools.combinations(U,2):
            if a[1]!=b[1]:yield [a,b]
    for i in range(12000):
        yield rng.sample(allvars,2+int(i%4==0))
allnodes=0
for j,edits in enumerate(changes()):
    state=[[a.copy()for a in x]for x in X]
    for q,k,i,d in edits:state[q][k][i]=(state[q][k][i]+d)%3
    val,cap=try_X(state,edits)
    allnodes+=cap
    if val is not None:
        print("FOUND mixed-mode edited",j,edits,"visited nodes",allnodes,flush=True)
        W.update(state=val,fit=[0,0])
        with open("C-FMM-1004-width4-corner-F3-witness.json","w")as f:json.dump(W,f)
        sys.exit(0)
    if j%1000==0:print("PROGRESS",j,"nodes",allnodes,flush=True)
print("NO HIT",j,allnodes)
