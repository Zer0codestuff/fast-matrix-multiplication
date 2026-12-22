#!/usr/bin/env python3
"""All finite outputs of the reanchored width-five tape, exact M2(F7)."""
from itertools import product
from pathlib import Path
from collections import defaultdict,Counter
from random import Random
import json

P=7
width=5
K=range(9); V=K
digit=lambda a,i:a//3**i%3
def add(a,b):
    return sum((digit(a,i)+digit(b,i))%3*3**i for i in range(2))
def neg(a):
    return sum(-digit(a,i)%3*3**i for i in range(2))
def mul(a,b):
    x,y=digit(a,0),digit(a,1);z,w=digit(b,0),digit(b,1)
    return (x*z-y*w)%3+3*((x*w+y*z)%3)
proj=lambda x:x%3
typ=lambda a,x:(proj(x)-proj(a))%3
steer=(1,3,4)   # s_t=r_t, u_t=s_t²; preserves pi(x−a)
def mv(g,v):
    a,x,b=g
    s=steer[typ(a,x)]; u=mul(s,s)
    return (add(a,mul(s,v)), add(x,mul(s,v)),
            add(add(b,neg(mul(mul(s,x),v))),neg(mul(2,mul(u,mul(v,v))))))
def phys(g):
    a,x,b=g
    return ((a,b),(x,add(mul(a,x),b)))
def left(A,X,B,p):
    a,b=p;return (add(a,A),add(add(b,neg(mul(X,a))),B))
def right(A,X,B,p):
    x,y=p;return (add(x,X),add(add(y,mul(A,x)),add(mul(A,X),B)))
def act(A,X,B,g):
    (a,b),x=left(A,X,B,(g[0],g[2])),add(g[1],X)
    return a,x,b

zero=(0,)*4
rng=Random(3118583)
ma=lambda a,b:tuple((x+y)%P for x,y in zip(a,b))
sc=lambda s,a:tuple(s*x%P for x in a)
def noncomm(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%P for i,j in product(range(2),repeat=2))
def msum(a):
    x=zero
    for v in a:x=ma(x,v)
    return x
vertices=list(product(K,repeat=2))
A={i:[tuple(rng.randrange(P) for z in range(4)) for j in range(width)] for i in vertices}
B={i:[tuple(rng.randrange(P) for z in range(4)) for j in range(width)] for i in vertices}
assert any(noncomm(A[i][0],B[i][0])!=noncomm(B[i][0],A[i][0]) for i in vertices)

S=[tuple(mul(d,m) for m in (1,2)) for d in (1,3,4,7)]  # four F3-lines minus zero
assert sum(map(len,S))==len(V)-1 and set().union(*map(set,S))==set(V)-{0}
edges=list(product(K,repeat=3))
F=width-1
jobs=[]
for j in range(F):
    jobs.extend(((j,j,0,0,S[j],1),(j,j,1,0,S[j],1),
                 (j,F,1,0,S[j],1),(F,j,0,0,S[j],-1)))
for j,k in product(range(F),repeat=2):
    if j!=k:
        for v in S[k]:jobs.append((j,k,1,v,tuple(add(a,neg(v)) for a in S[j]),-1))
assert all(0 not in offsets for _,_,_,_,offsets,_ in jobs)
bank={}
checks=Counter()
corr={g:zero for g in edges}
for l,r,c,v,offsets,eps in jobs:
    normal={t:(0,t,0) if c==0 else ((-t)%3,0,0) for t in range(3)}
    orbit=set()
    kernel={}
    for t,g in normal.items():
        C=Counter()
        for d in offsets:
            p=phys(mv(g,d))[1-c]
            C[p[0]%3,p[1],p[0]//3]+=1
            orbit.add((p[0]%3,p[1]))
        kernel[t]=C
    fkernel={(t,e,b,f):sum(C[e,b,h]*pow(2,(-f*h)%3,P) for h in range(3))%P
             for t,C in kernel.items() for e,b in orbit for f in range(3)}
    recovered={}
    for z,b in vertices:
        U=(z,z,b if c==0 else add(b,neg(mul(z,z))))
        fbank={}
        for e,j in orbit:
            data=[]
            for h in range(3):
                if c==0:
                    i,p=(z,b),right(*U,(e+3*h,j))
                else:
                    i,p=left(*U,(e+3*h,j)),(z,b)
                key=(l,r,i,p)
                if key not in bank:bank[key]=noncomm(A[i][l],B[p][r])
                data.append(bank[key])
            for f in range(3):
                fbank[e,j,f]=msum(sc(pow(2,(f*h)%3,P),a) for h,a in enumerate(data))
        for t in range(3):
            fj=[msum(sc(fkernel[t,e,j,f],fbank[e,j,f]) for e,j in orbit) for f in range(3)]
            for h in range(3):
                g=act(*U,(0,t+3*h,0) if c==0 else ((-t)%3+3*h,0,0))
                assert g not in recovered
                a=sc(pow(3,-1,P),msum(sc(pow(2,(-f*h)%3,P),x) for f,x in enumerate(fj)))
                checks["per_job_outputs"]+=1
                recovered[g]=a
    for g in edges:
        center=mv(g,v)
        raw=[]
        for d in offsets:
            if c==0:
                i,j=phys(center)[0],phys(mv(center,d))[1]
            else:
                i,j=phys(mv(center,d))[0],phys(center)[1]
            assert (l,r,i,j) in bank
            raw.append(noncomm(A[i][l],B[j][r]))
            checks["bank_uses_reanchored"]+=1
        assert msum(raw)==recovered[center]
        corr[g]=ma(corr[g],sc(eps,recovered[center]))

def sums(g,j):
    L=[phys(mv(g,d)) for d in (0,)+S[j]]
    return (msum(A[i][j] for i,h in L),msum(B[h][j] for i,h in L))
shared={}
for g in edges:
    for j in range(F):
        keys=(j,tuple(sorted(mv(g,d) for d in (0,)+S[j])))
        if keys not in shared:shared[keys]=noncomm(*sums(g,j))
assert len(shared)==F*len(edges)//3
for g in edges:
    i,p=phys(g)
    sa=[sums(g,j)[0] for j in range(F)]
    sb=[sums(g,j)[1] for j in range(F)]
    a=ma(msum(ma(sa[j],sc(-1,A[i][j])) for j in range(F)),A[i][F])
    b=ma(msum(ma(sb[j],sc(-1,B[p][j])) for j in range(F)),sc(-1,B[p][F]))
    # Explicit unanchored oracle. Distinct slots in S[j],S[k] are
    # literal positions relative to g, not those inferred by reanchoring.
    oracle=[]
    for j in range(F):
        for d in S[j]:
            s,t=phys(mv(g,d))
            oracle.extend((noncomm(A[i][j],B[t][j]),noncomm(A[s][j],B[p][j]),
                           noncomm(A[s][j],B[p][F]),sc(-1,noncomm(A[i][F],B[t][j]))))
            for k in range(F):
                if j==k:continue
                for e in S[k]:
                    assert d!=e
                    oracle.append(sc(-1,noncomm(A[s][j],B[phys(mv(g,e))[1]][k])))
                    checks["literal_mixed_uses"]+=1
    assert corr[g]==msum(oracle)
    ss=msum(shared[j,tuple(sorted(mv(g,d) for d in (0,)+S[j]))] for j in range(F))
    result=msum((ss,sc(-1,noncomm(a,b)),sc(-1,corr[g])))
    assert result==msum(noncomm(A[i][j],B[p][j]) for j in range(width))
    checks["ordered_output"]+=1
out={"label":"GF(9)","data":"M2(F7)","lanes":width,"spread":[list(x) for x in S],
     "jobs":len(jobs),"literal_physical_product_keys":len(bank),"finite_shared":len(shared),
     "checks":dict(checks)}
Path(__file__).with_name("RR-SPREAD-REANCHORED-WIDTH-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
