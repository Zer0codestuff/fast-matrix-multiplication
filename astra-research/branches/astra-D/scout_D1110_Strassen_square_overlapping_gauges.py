#!/usr/bin/env python3
"""Exact common-leg overlaps of conditional Strassen gauges."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from collections import Counter
import json
import numpy as np
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P,I
from verify_D873_DPS48_full_tangent import mod
X,_=standard();X=X.reshape(7,3,2,2)
BS=np.array([[[1,0],[0,-1]],[[0,1],[0,0]],[[0,0],[1,0]]],np.int64)
def line(u):
    v=tuple(map(int,u))
    return v if next(x for x in v if x)>0 else tuple(-x for x in v)
D=[]
for h in range(1,7):
    G=[]
    for a in range(3):
        O=X[h,a]
        u=line(next(v for v in O.T if np.any(v)))
        y=next(v for v in O if np.any(v))
        v=line([y[1],-y[0]])
        G.append((u,v))
    D.append(G)
Ls=sorted(set(t for u in D for v in u for t in v))
assert len(Ls)==3
def cflag(h,f):
    if not h:return f<<9
    z=0
    for a in range(3):
        if not (f>>a&1):continue
        u,v=D[h-1][a]
        z|=1<<(3*a+Ls.index(u))
        z|=1<<(3*((a+1)%3)+Ls.index(v))
    return z
F={(h,f):cflag(h,f)for h in range(7)for f in (0,7,6,5,3)}
def blocks(z):
    G=[(1<<a)for a in range(3)]
    def mark(a):return next(r for r in G if r>>a&1)
    for a in range(3):
        if (z>>(9+a))&1:
            d,e=mark(a),mark((a+1)%3)
            if d!=e:G.remove(d);G.remove(e);G.append(d|e)
    for r in G:
        g=tuple(a for a in range(3)if r>>a&1)
        u=0
        for a in g:u|=z>>(3*a)&7
        yield g,u
dim=[sum(3-u.bit_count()for g,u in blocks(z))for z in range(4096)]
def mask(s,axis):
    if s<2:return 7 if s==axis else 0
    return 7^(1<<(s-2))
def profile(R,C,S):
    rf={i:0 for i in R};cf={j:0 for j in C}
    for (i,j),s in zip(product(R,C),S):
        rf[i]|=F[j,mask(s,1)]
        cf[j]|=F[i,mask(s,0)]
    return sum(dim[f]for f in rf.values())+sum(dim[f]for f in cf.values()),rf,cf

def groups(z,rng):
    H=[None]*3;K=[None]*3;B=[]
    for g,u in blocks(z):
        W=[]
        for i,v in enumerate(Ls):
            if not u>>i&1:continue
            u0=np.array(v)
            W.append([int(np.linalg.det(np.stack([u0,N@u0])).round())for N in BS])
        if W:
            V,r=mod(np.array(W,np.int64)%P,P).nullspace()
            G=np.array(V.entries(),np.int64).reshape(3,3)[:,:r].T
        else:G=np.eye(3,dtype=np.int64)
        M=[q(np.einsum('t,tij->ij',x,BS))for x in G]
        while True:
            Y=q(I+sum((int(rng.integers(-4,5))*N for N in M),start=np.zeros((2,2),np.int64)))
            dt=int(Y[0,0]*Y[1,1]-Y[1,0]*Y[0,1])%P
            if dt:break
        Yinv=q(pow(dt,-1,P)*np.array([[Y[1,1],-Y[0,1]],[-Y[1,0],Y[0,0]]]))
        for a in g:H[a]=Y;K[a]=Yinv
        B.extend((g,N)for N in M)
    assert len(B)==dim[z]
    return np.array(H),np.array(K),B
def fix_h(Y,h,f):
    for a in range(3):
        if not f>>a&1:continue
        i=next(i for i in range(4)if X[h,a].ravel()[i])
        b=int(Y[h,a].ravel()[i])*pow(int(X[h,a].ravel()[i])%P,-1,P)%P
        assert b and np.array_equal(Y[h,a],q(b*X[h,a]))
        yield a,i,b
def normalize(Y,F):
    Z=Y.copy();V=[]
    for h,f in F.items():
        copies=list(fix_h(Y,h,f));fac=1
        for a,i,b in copies:fac=fac*b%P;Z[h,a]=X[h,a]
        if f==7:assert fac==1
        if f and f!=7:Z[h,next(a for a in range(3)if not f>>a&1)]*=fac
        V.append((h,f,copies,fac))
    return q(Z),V
def dn(Y,A,D,V):
    Z=D.copy()
    for h,f,copies,b in V:
        log=0
        for a,i,h0 in copies:
            y=int(D[h,a].ravel()[i])*pow(int(Y[h,a].ravel()[i])%P,-1,P)%P
            assert np.array_equal(q(D[h,a]),q(y*Y[h,a]))
            log+=y;Z[h,a]=0
        if f==7:assert log%P==0
        if f and f!=7:
            a=next(j for j in range(3)if not f>>j&1)
            Z[h,a]=q(b*D[h,a]+log*A[h,a])
    return q(Z)
def gen(R,C,S,seed):
    _,rf,cf=profile(R,C,S)
    rng=np.random.default_rng(seed)
    U=np.repeat(X[None],7,axis=0)%P;V=U.copy()
    UF={};VF={}
    FF={(i,j):s for (i,j),s in zip(product(R,C),S)}
    for axis,states,other,G,U0 in ((0,cf,R,UF,U),(1,rf,C,VF,V)):
        for t,z in states.items():
            H,K,B=groups(z,rng)
            Y=q(np.stack([H[a]@X[:,a]@K[(a+1)%3]for a in range(3)],axis=1))
            f={j:mask(FF[j,t]if not axis else FF[t,j],axis)for j in other}
            A,m=normalize(Y,f);U0[t]=A
            LL=[]
            for g,N in B:
                D=np.zeros_like(Y)
                for a in g:
                    D[:,a]+=N@Y[:,a]
                    D[:,(a-1)%3]-=Y[:,(a-1)%3]@N
                LL.append(dn(Y,A,D,m))
            G[t]=LL
    Q=np.array([[q(np.kron(U[j,i,a],X[j,a])+np.kron(X[i,a],V[i,j,a])-np.kron(X[i,a],X[j,a]))for a in range(3)]for i,j in product(range(7),repeat=2)])
    L=[]
    for h,k in product(range(49),range(2)):
        G=np.zeros_like(Q);G[h,k]=Q[h,k];G[h,2]=-Q[h,2];L.append(G.ravel())
    for axis,X0 in ((0,UF),(1,VF)):
        for t,LL in X0.items():
            for Z in LL:
                G=np.zeros_like(Q)
                for i,a in product(range(7),range(3)):
                    if axis==0:G[7*i+t,a]=np.kron(Z[i,a],X[t,a])
                    else:G[7*t+i,a]=np.kron(X[t,a],Z[i,a])
                L.append(G.ravel())
    for a,z in product(range(3),range(16)):
        F=np.eye(16,dtype=np.int64)[z].reshape(4,4)
        G=np.zeros_like(Q);G[:,a]=F@Q[:,a];G[:,(a-1)%3]=-Q[:,(a-1)%3]@F
        L.append(G.ravel())
    return Q,q(np.stack(L))

def scout(R,C,N=6000):
    rng=Random(111005+sum(R)*200+sum(C)*11)
    S=[rng.randrange(5)for _ in range(len(R)*len(C))]
    pp=profile(R,C,S)[0];out={}
    for i in range(N):
        if i%100==0:
            S=[rng.randrange(5)for _ in S];pp=profile(R,C,S)[0]
        j=rng.randrange(len(S));old=S[j];S[j]=rng.randrange(5)
        pv=profile(R,C,S)[0]
        if pv>=pp or rng.random()<0.03:pp=pv
        else:S[j]=old
        if any(s>=2 for s in S):out[tuple(S)]=pp
    return sorted(((p,S)for S,p in out.items()),reverse=True)
def main():
    matrix=np.zeros((16,16,16),np.int64)
    for i,j,k in product(range(4),repeat=3):matrix[4*i+j,4*j+k,4*k+i]=1
    out=[]
    rc=[((1,3),(0,1,2,3,4,5,6)),((1,3),(0,1,2,3)),((0,1,3),(0,1,2,3)),((1,2,3),(1,2,3)),((1,2,3),(1,2,3,4)),((1,2,3,4),(1,2,3,4)),((0,1,3),(0,1,3)),((0,1),(0,1,2,3,4,5,6))]
    for R,C in rc:
        zz=scout(R,C)
        print('r/c',R,C,'top projective counts',Counter(p for p,S in zz[:20]),flush=True)
        for k,(p,S) in enumerate(zz[:8]):
            if p<12:continue
            seed=111000+k+sum(R)*200+sum(C)*11
            Q,L=gen(R,C,S,seed)
            if not np.array_equal(matrix,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2)))):
                raise AssertionError((R,C,S,seed,'identity'))
            J=make(Q)
            assert not np.any(q(L@J)),(R,C,S,seed)
            x,y=gm(L),gm(J)
            out.append(dict(r=R,c=C,states=S,p=p,seed=seed,family_rank=x,full_nullity=2352-y))
            Path('scout-D1110-Strassen-square-overlapping-gauges.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
            print(out[-1],'' if x+y!=2352 else 'MATCH',flush=True)
if __name__=='__main__':main()
