"""Scout a simple rational parameter for the non-stabilizer slice using its 24-jet."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import numpy as np
from audit_F_DPS201_rank17_implicit_guess import numseries,f,p

def bm(s):
    C=[1];B=[1];L=0;m=1;b=1
    for n in range(len(s)):
        d=(s[n]+sum(C[i]*s[n-i] for i in range(1,L+1)))%p
        if not d:m+=1;continue
        C0=C.copy()
        while len(C)<len(B)+m:C.append(0)
        c=d*pow(int(b),-1,p)%p
        for i in range(len(B)):C[i+m]=(C[i+m]-c*B[i])%p
        if 2*L<=n:L=n+1-L;B=C0;b=d;m=1
        else:m+=1
    return L

def hom(s):
    N=len(s);assert s[0]==0 and s[1]==1
    R=np.zeros((N,N),dtype=np.int64);R[0,0]=1;R[1,:]=s
    for i in range(2,N):R[i,:]=np.convolve(R[i-1,:],s)[:N]%p
    # Inverse of the unit-triangular substitution matrix.
    I=np.eye(N,dtype=np.int64)
    for i in range(N-1,-1,-1):
        for j in range(i+1,N):
            x=R[i,j]
            if x:
                R[i,:]=(R[i,:]-x*R[j,:])%p;I[i,:]=(I[i,:]-x*I[j,:])%p
    assert np.array_equal(R,np.eye(N,dtype=np.int64))
    return I

def div(a,b):
    if not b[0]:return
    n=len(a)
    out=np.zeros(n,dtype=np.int64)
    v=pow(int(b[0]),-1,p)
    for i in range(n):out[i]=(int(a[i])-int(b[1:i+1]@out[i-1::-1] if i else 0))*v%p
    return out

def main():
    F=numseries()
    ids=[k for k in F if k[0] not in (0,3,5,6,7,13)]
    Q=np.array([[f(x) for x in F[k]] for k in ids],dtype=np.int64)
    best=None;res=[];W={}
    for i,u in zip(ids,Q):
        if not u[1]:continue
        w=u.copy();w[0]=0;w=w*pow(int(w[1]),-1,p)%p
        W[tuple(w)]=(i,None)
    for i,j in combinations(range(len(ids)),2):
        a,b=ids[i],ids[j]
        if a[:2]!=b[:2]:continue
        z=div(Q[i],Q[j])
        if z is None or not z[1]:continue
        z[0]=0;z=z*pow(int(z[1]),-1,p)%p
        W[tuple(z)]=(a,b)
    # Peek at 16 diverse active function series; only compute all rows once
    # a proposed reparametrization exhibits any gain in this fast slice.
    subset=np.array([i for i in range(len(ids)) if Q[i,1]])[:16]
    for w,k in W.items():
        I=hom(np.asarray(w,dtype=np.int64))
        V=Q[subset]@I%p
        small=Counter(bm(v) for v in V)
        ev=sum(v for i,v in small.items() if i<=9)
        if ev:
            V0=Q@I%p
            H=Counter(bm(v) for v in V0)
            s=sum(v for i,v in H.items() if 3<=i<=10)
            r=dict(parameter=k,profile=dict(H),score=s)
            res.append(r)
            if best is None or s>best:
                best=s
                print('improved',r,flush=True)
    stats=dict(sequences=len(W),base_profile=dict(Counter(bm(z) for z in Q)),hits=res)
    Path('audit_F_DPS201_reparameterized_series_result.json').write_text(json.dumps(stats,indent=2)+'\n')
    print({k:v if k!='hits' else len(v) for k,v in stats.items()},flush=True)
if __name__=='__main__':main()
