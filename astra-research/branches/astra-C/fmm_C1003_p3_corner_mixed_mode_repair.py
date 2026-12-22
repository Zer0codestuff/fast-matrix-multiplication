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
b=enc(mul_f(q)for q in keys)
for q in X:b=add(b,neg(term(q)))
print("constraints",len(keys),"initial residual",(b[0]|b[1]).bit_count(),flush=True)
cs=[]
for j,T0 in enumerate(X):
    TT=[]
    for k in range(3):
        F=[]
        for i in range(len(ids[k])):
            T=[q.copy()for q in T0];T[k]=[int(l==i)for l in range(len(ids[k]))]
            v=term(T)
            if any(v):F.append((v,(j,k,i)))
        TT.append(F)
    cs.append(TT)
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
# Prioritize gates touching one of the still-wrong coefficients, then larger local unions.
order=sorted(range(n),key=lambda j:-((cov(cs[j])&(b[0]|b[1])).bit_count()*300+cov(cs[j]).bit_count()))
suffix=[[]for _ in range(n+1)]
for h in reversed(range(n)):
    B=build(dict(suffix[h+1]),flat(cs[order[h]]))
    suffix[h]=list(B.items())
nodes=0
bad=Counter()
def dfs(h,B,word):
    global nodes
    nodes+=1
    V=reduce(b,B)
    if not any(V):return word
    if h==n:return None
    if any(reduce(V,build(B,[c for e,c in suffix[h]]))):
        bad[h]+=1;return None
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
print("DFS",nodes,"prunes",sorted(bad.items()),"answer",ans,flush=True)
if ans is not None:
    cols=sum([cs[j][k]for j,k in zip(order,ans)],[])
    B={}
    for j,(V,c)in enumerate(cols):
        P=1<<j;Q=0
        # coefficient-vector arithmetic uses the same representation with separate mask
        cm=(1<<len(cols))-1
        def addc(a,b):
            a0,a1=a;b0,b1=b;an=(a0|a1)^cm;bn=(b0|b1)^cm
            return ((a0&bn)|(a1&b1)|(an&b0),(a1&bn)|(a0&b0)|(an&b1))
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
        X[j][k][z]=(X[j][k][z]+((coef[0]>>i)&1)+2*((coef[1]>>i)&1))%3
    F=enc(mul_f(q)for q in keys)
    for T in X:F=add(F,neg(term(T)))
    assert not any(F)
    W.update(state=X,fit=[0,0])
    with open("C-FMM-1003-width4-corner-F3-witness.json","w") as f:json.dump(W,f)
    print("EXACT GRADED F3 rank11 corner model, no ghosts in constrained entries")
