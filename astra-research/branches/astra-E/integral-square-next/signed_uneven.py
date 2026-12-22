#!/usr/bin/env python3
"""Signed weighted Pan identity with independent fine-block supports at the three vertices."""
from pathlib import Path
import numpy as np
from itertools import product, permutations
from collections import defaultdict, Counter
import gzip, json,hashlib, math, sys
H=Path(__file__).resolve().parent
S=H.parents[1]/'ultra-five-square-lifting'/'integral-lita'
D=H.parent/'integral-square'
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from core import sh

# This is the ordinary integer 2x2 trace tape from the existing Signed Pan checkpoint.
L=tuple(zip(
[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)],
[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)],
[(1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0)]))
for a,b,c in product(range(4),repeat=3):
    assert sum(x[a]*y[b]*z[c]for x,y,z in L)==int(a%2==b//2 and b%2==c//2 and c%2==a//2)

def layout(d,trim,diff=(0,0,0)):
    # trim[a][h] is the actual set of macro labels absent at vertex a/fine channel h.
    w=(1,)*(d//2)+(-1,)*(d//2)+(1,)
    assert sum(w)==1
    E=[];P=[]
    for a,ch in enumerate(trim):
        s=[tuple(j for j in range(d)if j not in rm)for rm in ch]
        ids=[]
        t=0
        for h in range(2):
            assert sum(w[j]for j in s[h])==1
            r=d-1 if diff[a]==0 else diff[a]-1
            if r not in s[h]:r=d-1
            assert r in s[h] and w[r]==1
            u={}
            for j in s[h]:
                if j!=r:u[j]=t;t+=1
            ids.append((r,u))
        n=t
        U,V=[{}for _ in range(2*d)],[{}for _ in range(2*d)]
        for h,(r,u) in enumerate(ids):
            for j in s[h]:
                a0=h*d+j
                if j==r:U[a0]={k:-w[i]for i,k in u.items()}
                else:U[a0]={u[j]:1}
                V[a0]={k:((w[i]if i==j else 0)-1)for i,k in u.items()if i!=j or w[i]!=1}
        for h in range(2):
            for i in range(n):
                assert sum(w[j]*U[h*d+j].get(i,0)for j in range(d))==0
                assert sum(w[j]*V[h*d+j].get(i,0)for j in range(d))==0
        for i,j in product(range(n),repeat=2):
            assert sum(w[h%d]*V[h].get(i,0)*U[h].get(j,0)for h in range(2*d))==(i==j)
        E.append(U);P.append(V)
    X=[[
      {i*n+j:u*v for i,u in E[a][h*d+x].items()for j,v in P[(a+1)%3][g*d+y].items()}
      for h,g,x,y in product(range(2),range(2),range(d),range(d))]
      for a in range(3)]
    return n,w,X

def template(d):
    w=(1,)*(d//2)+(-1,)*(d//2)+(1,)
    def at(h,g,i,j):return (2*h+g)*d*d+i*d+j
    R=[]
    for h in range(2):
        for i,j,k in product(range(d),repeat=3):
            if i<=j<k or k<j<=i:
                f=((at(h,h,i,j),1),(at(h,h,j,k),1),(at(h,h,k,i),1))
                R.append((w[i]*w[j]*w[k],(f,f,f),0))
    for h,i,j,k in product(range(2),range(d),range(d),range(d)):
        v=1-h
        a=((at(h,h,i,j),-1),(at(v,h,j,k),1),(at(h,v,k,i),1))
        b=((at(h,v,j,k),1),(at(h,h,k,i),1),(at(v,h,i,j),1))
        c=((at(v,h,k,i),-1),(at(h,v,i,j),1),(at(h,h,j,k),1))
        R.append((w[i]*w[j]*w[k],(a,b,c),1))
    pairs=[(0,0),(1,0),(0,1),(1,1)]
    for i,j in product(range(d),repeat=2):
        cols=[at(h,v,i,j)for h,v in pairs]
        for a,b,c in L:
            U=list(a);V=list(b);W=list(c)
            if i==j:
                g=1-9*w[i]
                if b[1]:
                    assert a==(1,0,0,0) or c==(0,0,0,1)
                    assert not (a==(1,0,0,0) and c==(0,0,0,1))
                    V=[g*b[0],b[1],g*b[2],g*b[3]]
                    if a!=(1,0,0,0):U[0]*=g
                    if c!=(0,0,0,1):W[3]*=g
                else:U[0]*=g;W[3]*=g
            W[1]*=-1;W[2]*=-1
            R.append((-w[i]*w[j],tuple(tuple((i,c)for i,c in zip(cols,t)if c)for t in (U,V,W)),2))
    assert len(R)==2*(d**3-d)//3+2*d**3+7*d*d
    return R

def stock(d,trim,R=None,diff=(0,0,0)):
    n,w,X=layout(d,trim,diff);Y=[[]for _ in range(3)]
    if R is None:R=template(d)
    f={}
    def row(a,z):
        j=(a,z)
        if j not in f:
            if len(z)==1:
                g,c=z[0];dst={i:c*k for i,k in X[a][g].items()}
            else:
                g=defaultdict(int)
                for i,c in z:
                    for j0,k in X[a][i].items():g[j0]+=c*k
                dst={i:k for i,k in g.items()if k}
            f[j]=dst
        return f[j]
    Z=[]
    for a,y,l in R:
        U=tuple(row(i,y[i])for i in range(3))
        if all(U):Z.append((a,U));Y[l].append(a)
    return n,Z,list(map(len,Y))

def norm(t):
    x=sorted(t.items());c=math.gcd(*(v for _,v in x))
    if x[0][1]<0:c=-c
    return c,tuple((i,v//c)for i,v in x)

def fused(Z,order=(0,1,2),passes=2):
    K={}
    def decom(t):
        k=tuple(sorted(t.items()))
        if k not in K:K[k]=norm(t)
        return K[k]
    X=[(g*math.prod(c for c,_ in L),tuple(v for _,v in L))for g,t in Z for L in [[decom(q)for q in t]]]
    for _ in range(passes):
        n=len(X)
        for i in order:
            j,k=(i+1)%3,(i+2)%3;R={}
            for q,t in X:
                h=(t[j],t[k])
                if h not in R:R[h]=defaultdict(int)
                T=R[h]
                for u,v in t[i]:T[u]+=q*v
            X=[]
            for (A,B),c in R.items():
                c={i:u for i,u in c.items()if u}
                if not c:continue
                q,t=norm(c)
                v=[None]*3;v[i],v[j],v[k]=t,A,B
                X.append((q,tuple(v)))
        if len(X)==n:break
    return X

def cases(d,n):
    m=d-1
    if n==2*m:return [tuple(((),())for a in range(3))]
    assert n==2*m-2
    W=((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2))
    out=[]
    for h,u,v in product(product(range(2),repeat=3),W,W):
        T=[]
        for a in range(3):
            x=[(),()];x[h[a]]=(u[a],d//2+v[a]);T.append(tuple(x))
        out.append(tuple(T))
    return out

def rawcounts(ts,d,pool):
    M=np.zeros((len(pool),3,4*d*d+1),dtype=bool)
    for it,t in enumerate(pool):
        for a in range(3):
            b=(a+1)%3
            for h,g,i,j in product(range(2),range(2),range(d),range(d)):
                M[it,a,(2*h+g)*d*d+i*d+j]=i not in t[a][h] and j not in t[b][g]
    ids=np.full((3,len(ts),3),4*d*d,dtype=np.int32)
    for i,(_,r,_)in enumerate(ts):
        for a,row in enumerate(r):
            for j,(k,c)in enumerate(row):ids[a,i,j]=k
    good=np.ones((len(pool),len(ts)),dtype=bool)
    for a in range(3):good&=np.any(M[:,a,ids[a,:,:]],axis=2)
    return good.sum(axis=1).tolist()

def main():
    n=int(sys.argv[1])if len(sys.argv)>1 else 22
    d=int(sys.argv[2])if len(sys.argv)>2 else n//2+(1 if n%4==0 else 2)
    cap=int(sys.argv[3])if len(sys.argv)>3 else 8
    T=template(d);C=cases(d,n);P=rawcounts(T,d,C)
    counters=Counter(P);print('RAW',n,d,len(C),sorted(counters.items()),flush=True)
    order=sorted(range(len(C)),key=lambda i:(P[i],i))
    cand=[]
    best=None
    for i in dict.fromkeys(order[:cap]+[len(C)-1,0,max(range(len(P)),key=P.__getitem__)]):
        trim=C[i];m,R,sec=stock(d,trim,T);assert m==n and len(R)<=P[i]
        win=None
        for o in [(0,1,2),(2,1,0),(1,0,2)]:
            v=fused(R,o)
            if win is None or len(v)<win[0]:win=len(v),v,o
        Z=win[1]
        cand.append(dict(case=i,omitted=trim,theoretical_support_upper=P[i],true_nonzero=len(R),raw_by_section=sec,active=len(Z),merge_order=win[2]))
        print('EXACT TAPE',n,cand[-1],flush=True)
        if best is None or len(Z)<len(best[0]):best=Z,cand[-1]
    Z,b=best
    pf=H/f'signed-uneven-{n}-m{len(Z)}.json.gz'
    obj=dict(n=n,products=len(Z),terms=Z,details=dict(anchor=d-1,d=d,mode='trace coefficients',plan=b,
              base_source_sha=sh(S/'signed_pan7.py'),signed_proof_sha=sh(S/'SIGNED-PAN-CHECKPOINT.md')))
    pf.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    p=H/f'signed-uneven-{n}-census.json';p.write_text(json.dumps(dict(size=n,ambient=d,cases=len(C),
         raw_support_histogram=sorted(counters.items()),compiled=cand,artifact=pf.name,artifact_sha=sh(pf)),indent=2)+'\n')
    print(p,sh(p),pf,sh(pf),flush=True)
if __name__=='__main__':main()
