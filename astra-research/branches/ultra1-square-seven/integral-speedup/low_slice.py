#!/usr/bin/env python3
"""Unit-weight, low-rank Laurent slices via integral formal implicit functions."""
from speedup import H,K,t,src,val,unit,integral_lead,nz,eye,invert,transpose,basis_mod,jet
import numpy as np
from itertools import product,combinations,permutations
from pathlib import Path
import random,time,json,sys
import sympy as sp

P=65521

def split_basis(W,a,b):
    # Regular vector basis plus exact coordinates in the original dyad slots.
    r=len(W);X=[]
    for j,(A,B,_) in enumerate(W):
        L={i*b+k:u*v for (i,u),(k,v)in product(A.items(),B.items())if u and v}
        X.append((L,{j:K.one}))
    G=[]
    while X:
        Q=[]
        for C,D in X:
            if not C:continue
            w=min(val(u)for u in C.values())
            Q.append(({i:u*t**-w for i,u in C.items()},{i:u*t**-w for i,u in D.items()}))
        X=Q
        if not X:break
        O=[]
        for k,(C,D)in enumerate(X):
            for i,v in C.items():
                if val(v)==0 and unit(v):
                    O.append((len(v.numer)+len(v.denom),len(C),len(D),k,i))
        if not O:raise ValueError('no unit leading pivot in remaining dyad chart')
        *_,k,i=min(O)
        C,D=X.pop(k);v=C[i];C={j:u/v for j,u in C.items()};D={j:u/v for j,u in D.items()}
        G.append((C,D,i))
        for k,(A,B)in enumerate(X):
            if i not in A:continue
            w=A[i]
            X[k]=({j:v for j in A.keys()|C.keys() if (v:=A.get(j,K.zero)-w*C.get(j,K.zero))},
                  {j:v for j in B.keys()|D.keys() if (v:=B.get(j,K.zero)-w*D.get(j,K.zero))})
    assert len(G)==r,'dyad family is not independent'
    return G

def j0(U,a,b,k):
    C=np.empty((a,b),dtype=object);C[:]=0
    for i,w in U.items():
        C[i//b,i%b]=jet(w,k).get(k,0)
    return C

def native_target(n,z):
    M=np.zeros((n*n,n*n),dtype=object)
    for i,j,k in product(range(n),repeat=3):
        M[i*n+j,j*n+k]=z[k,i]
    return M

def output_weights(W,z):
    n=z.shape[0]
    return [sum((int(z[i//n,i%n])*u for i,u in C.items() if z[i//n,i%n]),K.zero)for _,_,C in W]

def slice_M(W,n,d):
    M={}
    for (A,B,C),v in zip(W,d):
        if not v:continue
        for (i,u),(j,k)in product(A.items(),B.items()):
            w=i*n+j
            M[w]=M.get(w,K.zero)+u*k*v
    return nz(M)

def int_inv(A):
    a=sp.Matrix(A.tolist());d=a.det()
    if d not in (-1,1):return None
    return np.array(a.inv().tolist(),dtype=object)

def choose_pivot(X,r,rr,cap=12):
    a,b=X.shape
    for k in range(cap):
        co=list(range(b));ro=list(range(a))
        if k:rr.shuffle(co);rr.shuffle(ro)
        C=basis_mod(([int(X[i,j])%P for i in range(a)]for j in range(b)) if False else [[int(X[i,j])%P for i in range(a)]for j in range(b)],co,P)
        if len(C)!=r:return None
        R=basis_mod([[int(X[i,j])%P for j in C]for i in range(a)],ro,P)
        if len(R)!=r:return None
        P0=int_inv(X[np.ix_(R,C)])
        if P0 is not None:return R,C,P0
    return None

def tangent(G,X,s,rr):
    m,n=X.shape
    p=choose_pivot(X,s,rr)
    if not p:return 0,None
    I,J,V=p;S=[i for i in range(m)if i not in I];T=[j for j in range(n)if j not in J]
    Y=V@X[np.ix_(I,T)];Z=X[np.ix_(S,J)]@V
    def lin(A):return (A[np.ix_(S,T)]-A[np.ix_(S,J)]@Y-Z@A[np.ix_(I,T)]+Z@A[np.ix_(I,J)]@Y).reshape(-1).tolist()
    L=np.array([lin(A) for A in G],dtype=object).T
    p=L.shape[0];r=L.shape[1];keys=list(range(r));J0=basis_mod([[int(x)%P for x in L[:,j]]for j in keys],keys,P)
    if len(J0)!=p:return len(J0),None
    for k in range(24):
        if k:rr.shuffle(keys)
        J0=basis_mod([[int(x)%P for x in L[:,j]]for j in range(r)],keys,P)
        F=int_inv(L[:,J0])
        if F is not None:return p,(I,J,S,T,V,L,J0,F)
    return p,None

def probes(n,cap,rr):
    assert n==3
    for a,b in product(range(n),repeat=2):
        for c,d in product(range(n),repeat=2):
            if a<c and b!=d:
                M=np.zeros((n,n),dtype=object);M[a,b]=1;M[c,d]=1;yield M
                M=M.copy();M[c,d]=-1;yield M
    for k in range(cap):
        A=np.eye(n,dtype=object);B=np.eye(n,dtype=object)
        for U in [A,B]:
            for _ in range(rr.randrange(1,5)):
                i,j=rr.sample(range(n),2);U[i,:]=U[i,:]+rr.choice([-1,1])*U[j,:]
        yield A[:,:2]@B[:2,:]

def rebuild(W,n,z,S,G,chart,N,rounds=120):
    d0=output_weights(W,z);M0=slice_M(W,n*n,d0);D=n*n;r=len(W)
    if any(val(x)<0 for x in M0.values()):raise ValueError('invalid native slice')
    I,J,R,C,V,L,K0,Linv=chart
    masks=[np.ix_(i,j)for i,j in [(I,J),(I,C),(R,J),(R,C)]]
    arr0=[j0(M0,D,D,k)for k in range(N+1)]
    Bd=[[j0(A,D,D,k)for A,B,p in G]for k in range(N)]
    rr=random.Random(74113);N0=[i for i in range(r)if i not in K0]
    first=[min((val(B.get(i,K.zero))for A,B,p in G if B.get(i,K.zero)),default=0) for i in range(r)]
    low=min(first+list(val(v)for v in d0 if v)+[0])
    def weight_jets(U):
        weights=[]
        for i in range(r):
            hi=N+first[i];D0=jet(d0[i],hi)
            for k,x in enumerate(U,1):
                for j,u in enumerate(x):
                    if u:
                        for a,w in jet(G[j][1].get(i,K.zero),hi-k).items():
                            D0[a+k]=D0.get(a+k,0)+int(u)*w
            D0=nz(D0)
            weights.append((min(D0),D0[min(D0)])if D0 else None)
        return weights
    def residual(A,Y,k):
        P,B,C,D=[A[k][ix]for ix in masks]
        Q=V@(B-sum((A[j][masks[0]]@Y[k-j]for j in range(1,k+1)),np.zeros(B.shape,dtype=object)))
        F=D-C@Y[0] if k else D-C@Q
        if k:
            F-=A[0][masks[2]]@Q
            for j in range(1,k):F-=A[j][masks[2]]@Y[k-j]
        return Q,F
    best=0
    for trial in range(rounds):
        Y=[];U=[];A=[M.copy()for M in arr0]
        if trial==0:v0=[0]*len(N0)
        else:v0=[rr.choice([-1,0,0,0,1]) for _ in N0]
        for k in range(N+1):
            Q,F=residual(A,Y,k)
            if k:
                z0=np.zeros(r,dtype=object)
                if k==1:z0[N0]=v0
                z0[K0]=-Linv@(F.reshape(-1)+L@z0)
                for j,v in enumerate(z0):
                    if v:
                        for l in range(k,N+1):A[l]+=v*Bd[l-k][j]
                U.append(z0)
                Q,F=residual(A,Y,k)
            assert not np.any(F)
            Y.append(Q)
        weights=weight_jets(U)
        m=sum(x is not None and abs(x[1])==1 for x in weights)
        if m>best:
            best=m;print('unit scout',m,'of',r,'slice',z.tolist(),'trial',trial,'weights',weights,flush=True)
        if m==r:return dict(slice=z.tolist(),rank=len(I),prefix=N,weights=weights,pivot_rows=I,pivot_cols=J,u_pivots=K0,u=[x.tolist()for x in U]),m
        # First few coefficients of a root already force its earliest non-unit.
        if trial==0 and all(x is not None for x in weights) and not N0:break
    return None,best

def run(name,cap):
    D,W,T=src(name);n=int(D[0]**.5);assert n*n==D[0]==D[1]==D[2]
    rr=random.Random(711);tt=time.monotonic();R=[]
    for order in [(0,1,2),(1,2,0),(2,0,1)]:
        WW=[tuple(V[i]for i in order)for V in W]
        G=split_basis(WW,n*n,n*n);J0=[j0(A,n*n,n*n,0)for A,B,p in G];score={};seen=set();hits=0;best=0
        print(name,order,'regular dyads',len(G),'elapsed',round(time.monotonic()-tt,3),flush=True)
        for z in probes(n,cap,rr):
            key=tuple(z.reshape(-1));X=native_target(n,z)
            if key in seen:continue
            seen.add(key);d,C=tangent(J0,X,2*n,rr);score[d]=score.get(d,0)+1
            if C:
                hits+=1
                print('unit Jacobian',name,order,z.tolist(),'hit',hits,flush=True)
                C0,m=rebuild(WW,n,z,n*n,G,C,3,36)
                best=max(best,m)
                if C0:
                    obj=dict(source=name,orientation=order,source_rank=len(W),**C0)
                    (H/f'unit-lift-{name}-{"".join(map(str,order))}.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
                    print('VERIFIED UNIT LOW SLICE',obj,flush=True);break
                if hits>=12:break
        row=dict(source=name,orientation=order,probes=len(seen),max_jacobian=max(score,default=0),histogram=score,integral_implicit_charts=hits,max_units=best)
        R.append(row);print(row,'elapsed',round(time.monotonic()-tt,3),flush=True)
        (H/f'low-slice-{name}-audit.json').write_text(json.dumps(R,separators=(',',':'))+'\n')

if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
