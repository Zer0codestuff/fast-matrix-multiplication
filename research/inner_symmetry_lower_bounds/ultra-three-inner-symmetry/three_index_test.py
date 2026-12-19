#!/usr/bin/env python3
"""Explicit independent-S3^3 208-product 6x6 MM in F4; all 216 rotations checked."""
from itertools import product
from collections import Counter
import json,argparse
from modular6_test import G,group,ST,fmul,fsum,dot
N=6
Z=(1,2,3)
def mkbase():
    Q=[];Qi=[]
    for a,b in G:
        rr=[];bb=[]
        for x,reps in ((0,(1,)),(1,(1,2))):
            for h in (1,2):
                for t in reps:
                    k=h*x*b%3
                    rr.append(Z[k] if a==h*t%3 else 0)
                    bb.append(Z[-k%3] if a==h*t%3 else 0)
        Q.append(rr);Qi.append(bb)
    V=list(zip(*Qi))
    for i,j in product(range(6),repeat=2):assert dot(Q[i],[v[j] for v in V])==int(i==j)
    return Q,V
def build():
    Q,V=mkbase();ts=[]
    blocks=((0,),(1,),(2,3),(4,5))
    def coordinates(uu,ii,jj):
        return tuple(fsum(fmul(fmul(V[ii[a]][i],uu[a*len(jj)+b]),Q[j][jj[b]]) for a,b in product(range(len(ii)),range(len(jj)))) for i,j in product(range(N),repeat=2))
    def stamp(ii,jj,kk,t):
        u,v,w=t
        wz=tuple(w[i*len(kk)+k] for k,i in product(range(len(kk)),range(len(ii))))
        ts.append((coordinates(u,ii,jj),coordinates(v,jj,kk),coordinates(wz,kk,ii)))
    for ii,jj,kk in product(blocks,repeat=3):
        m,n,p=map(len,(ii,jj,kk))
        if min(m,n,p)>1:
            for t in ST:stamp(ii,jj,kk,t)
        else:
            for i,j,k in product(range(m),range(n),range(p)):
                stamp(ii,jj,kk,([int(a==i*n+j) for a in range(m*n)],
                                [int(a==j*p+k) for a in range(n*p)],
                                [int(a==i*p+k) for a in range(m*p)]))
    assert len(ts)==208
    return ts
def sig(t):
    x,y,z=t;a=next(v for v in x if v);b=next(v for v in y if v)
    return (tuple(fmul(q,fmul(a,a)) for q in x),tuple(fmul(q,fmul(b,b)) for q in y),tuple(fmul(q,fmul(a,b)) for q in z))
def sparse(t):return [[(i,z) for i,z in enumerate(v) if z] for v in t]
def coeff(ts):
    D=[0]*46656
    for t in ts:
        x,y,z=sparse(t)
        for i,u in x:
            for j,v in y:
                base=(i*36+j)*36;c=fmul(u,v)
                for k,w in z:D[base+k]^=fmul(c,w)
    for i,j,k in product(range(36),repeat=3):
        a,b=divmod(i,6);c,d=divmod(j,6);e,f=divmod(k,6)
        assert D[(i*36+j)*36+k]==int(b==c and d==e and f==a)
    return len(D)
def symmetries(ts):
    S=Counter(map(sig,ts));assert len(S)==208
    mats=[[G.index(group(g,h)) for h in G] for g in G]
    inds={}
    for i,j in product(range(6),repeat=2):inds[i,j]=tuple(6*a+b for a,b in product(mats[i],mats[j]))
    out=[]
    for i,j,k in product(range(6),repeat=3):
        B=[]
        for x,y,z in ts:
            B.append(sig((tuple(x[l] for l in inds[i,j]),tuple(y[l] for l in inds[j,k]),tuple(z[l] for l in inds[k,i]))))
        assert Counter(B)==S
        out.append(sum(sig(x)==y for x,y in zip(ts,B)))
    return dict(actions=len(out),fixed_count_histogram=dict(sorted(Counter(out).items())))
def check(ts):return dict(shape=(6,6,6),products=len(ts),ring="F2[z]/(z²+z+1)",equations=coeff(ts),**symmetries(ts))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');f=p.parse_args()
    ts=build();m=check(ts)
    print(json.dumps(dict(metadata=m,factors=[sparse(t) for t in ts]) if f.factors else m,separators=(',',':')))
