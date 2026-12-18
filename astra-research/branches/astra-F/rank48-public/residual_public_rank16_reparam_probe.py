#!/usr/bin/env python3
'''Search natural (projective coordinate) parameters for rational chart curves.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time
D=Path(__file__).resolve().parent
P=1000003

def conv(a,b,n,p=0):
    z=[0]*n
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n-i]):z[i+j]+=x*y
    return [x%p for x in z] if p else z

def inv(a,n,p=0):
    v=pow(int(a[0]),-1,p) if p else 1/a[0];b=[v]
    for i in range(1,n):
        w=-sum(a[j]*b[i-j] for j in range(1,min(i+1,len(a))))*v;b.append(w%p if p else w)
    return b

def u_series(a,b,n,p=0):
    S=conv(a,inv(b,n,p),n,p);c=S[0];d=S[1]
    if not d:return None
    u=pow(int(d),-1,p) if p else 1/d
    r=[0]+[v*u for v in S[1:]]
    return [v%p for v in r] if p else r

def powers_inv(r,n,p=0):
    v=inv(r[1:],n-1,p);x=[1]+[0]*(n-2);T=[0]
    for k in range(1,n):
        x=conv(x,v,n-1,p);w=pow(k,-1,p)*x[k-1] if p else x[k-1]/F(k);T.append(w%p if p else w)
    H=[[1]+[0]*(n-1)]
    for i in range(1,n):H.append(conv(H[-1],T,n,p))
    return H

def comp(S,H,p=0):
    n=len(S);V=[sum(S[j]*H[j][k] for j in range(k+1)) for k in range(n)]
    return [x%p for x in V] if p else V

def fits(V,pa,qa,p=P):
    A=[[V[n-j] for j in range(1,qa+1)]+[V[n]] for n in range(pa+1,len(V))]
    k=0
    for j in range(qa):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k];q=pow(int(A[k][j]),-1,p);a=[x*q%p for x in A[k]]
        for i in range(k+1,len(A)):
            if A[i][j]:v=A[i][j];A[i]=[(x-v*y)%p for x,y in zip(A[i],a)]
        k+=1
    return all(not r[-1] for r in A[k:])

def main(n,o):
    H=json.loads((D/(n+'_public_rank16_formal_curves_'+str(o)+'.json')).read_text());Q=[];t0=time.monotonic()
    count=0
    for d in H['directions']:
        S=[[F(a) for a in v] for v in d['series']];S=list(zip(*S));T=[[a.numerator*pow(a.denominator,-1,P)%P for a in v] for v in S];n0=o+1
        X=[i for i,v in enumerate(T) if not fits(v,5,5)];print('direction',d['direction'],'unstable coordinates',len(X),flush=True)
        if len(X)>18:X=X[::max(1,len(X)//12)][:18]
        one=[1]+[0]*o;Y=set();scores=[]
        def add(i,j):
            v=u_series(T[i],one if j<0 else T[j],n0,P)
            if v is None or tuple(v) in Y:return
            Y.add(tuple(v));H0=powers_inv(v,n0,P)
            tests=[comp(T[k],H0,P) for k in X]
            m=sum(fits(t,5,5) for t in tests);scores.append((m,i,j))
        for i in range(384):add(i,-1)
        for k,m in product(range(16),range(3)):
            a=24*k+8*m
            for i,j in product(range(a,a+8),repeat=2):
                if T[j][0] and i!=j:add(i,j)
        scores.sort(reverse=True)
        print('direction',d['direction'],'tested params',len(Y),'probe count',len(X),'top',scores[:12],'elapsed',round(time.monotonic()-t0,1),flush=True)
        for sc,i,j in scores[:8]:
            if sc<max(2,len(X)//2):continue
            v=u_series(S[i],tuple(map(F,one)) if j<0 else S[j],n0);H0=powers_inv(v,n0)
            V0=[comp(T0,H0) for T0 in S]
            row=[[str(x[k]) for x in V0] for k in range(n0)]
            Q.append({'direction':d['direction'],'parameter':[i,j],'score':sc,'series':row});count+=1
    (D/(n+'_public_rank16_formal_curves_'+str(o)+'_reparam.json')).write_text(json.dumps({'order':o,'directions':Q},separators=(',',':'))+'\n')
    print('retained exact reparametrizations',count,flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 16)
