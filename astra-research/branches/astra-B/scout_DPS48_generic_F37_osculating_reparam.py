"""Find rational parameterizations of generic 12-term F37 packet lifts on DPS5D."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from flint import nmod_mat
import numpy as np
import json,time,sys

def divide(a,b,p):
    q=np.zeros(len(a),dtype=np.int64);g=pow(int(b[0]),-1,p)
    for i,w in enumerate(a):q[i]=(int(w)-int(b[1:i+1]@q[i-1::-1] if i else 0))*g%p
    return q
def norm(a,p):
    if not a[1]:return None
    b=a.copy();b[0]=0
    return b*pow(int(b[1]),-1,p)%p
def translate(X,a,p):
    n=len(a);T=np.zeros((n,n),dtype=np.int64);T[0,0]=1
    for k in range(1,n):T[:,k]=np.convolve(T[:,k-1],a)[:n]%p
    W=X.copy()
    for i in range(1,n):W[i]=(X[i]-T[i,:i]@W[:i])%p
    return W
def pade(F,p,num,den):
    if den==0:
        if np.any(F[num+1:]):return None
        return [1],F[:num+1]
    A=[]
    for i in range(num+1,len(F)):
        W=np.asarray([(F[i-j]if i>=j else np.zeros(F.shape[1],dtype=np.int64))for j in range(1,den+1)]+[(-F[i])%p],dtype=np.int64).T
        A.extend(W.tolist())
    R,k=nmod_mat(A,p).rref();V=[next(j for j in range(den+1)if R[i,j])for i in range(k)]
    if den in V:return None
    X=[1]+[0]*den
    for i,j in enumerate(V):X[1+j]=int(R[i,den])
    N=np.zeros((num+1,F.shape[1]),dtype=np.int64)
    for j in range(num+1):N[j]=sum((x*F[j-i]for i,x in enumerate(X)if x and i<=j),np.zeros(F.shape[1],dtype=np.int64))%p
    while len(X)>1 and not X[-1]:X.pop()
    return X,N
def go(p,idx,d,avoid,cap):
    H=json.loads(Path(f'DPS48-FIVE-CHART-F37-GENERIC-FORMAL-s{idx}-p{p}-d{d}.json').read_bytes());O=[]
    for J in H:
        r=J['packet'];V=np.asarray(J['series'],dtype=np.int64);n=V.shape[1];m=len(J['slots']);F0=J['mode_dims'];g=[];k=0
        for a,w in enumerate(F0):
            for i in range(m):g.append(list(range(k,k+w)));k+=w
        assert k==n
        # Osculating projective lines: eliminate leading Taylor rows
        # and divide forms of neighboring vanishing orders.  If a factor
        # parametrizes a rational normal curve, its two highest such rows
        # automatically give a linear-fractional parameter.
        A=[]
        for G0 in g:
            M,n0=nmod_mat(V[:,G0].T.tolist(),p).rref()
            T=np.asarray(M.tolist(),dtype=np.int64)
            support=[int(np.flatnonzero(T[i])[0])for i in range(n0)]
            for i,j in product(range(n0),repeat=2):
                k=support[i]
                if support[j]-k!=1:continue
                U=divide(T[j,k:],T[i,k:],p)
                U=np.pad(U,(0,k));U=norm(U,p)
                # The last k coefficients are not known after cancellation.
                if U is not None:A.append((G0[0],i,j,k,U))
        A.append((-1,0,0,0,np.asarray([0,1]+[0]*d)[:len(V)]))
        done=set();E=[];tt=time.monotonic()
        for w,i,j,k,S in A:
            S=S[:len(V)-k]
            if S is None:continue
            u=tuple(map(int,S))
            if u in done:continue
            done.add(u);T=translate(V[:len(S)],S,p)
            # Fast screening by all 8 coordinates of two maximally moving factors.
            Y=sorted(g,key=lambda G:int(np.count_nonzero(T[3:,G])),reverse=True)
            if any(pade(T[:,G],p,cap,cap)is None for G in Y[:3]):continue
            Z=[];modes=sorted(product(range(cap+1),repeat=2),key=lambda q:(sum(q),max(q)))
            for G in g:
                a=None
                for n0,d0 in modes:
                    Q0=pade(T[:,G],p,n0,d0)
                    if Q0 is not None:a=Q0;break
                if a is None:break
                den,N=a;Z.append(dict(slots=G,den=den,num=N.tolist()))
            if len(Z)!=len(g):continue
            E.append(dict(parameter=[w,i,j,k],normalized_series=S.tolist(),factors=Z))
            print('FOUND',r,w,i,j,k,'max degrees',max(len(Q0['num'])for Q0 in Z)-1,max(len(Q0['den'])for Q0 in Z)-1,'tested',len(done),'t',time.monotonic()-tt,flush=True)
            if len(E)>=6:break
        O.append(dict(packet=r,fits=E,tested=len(done)))
        Path(f'DPS48-FIVE-CHART-F37-GENERIC-OSCULATION-PADE-cap{cap}-s{idx}-p{p}-d{d}.json').write_text(json.dumps(O,separators=(',',':'))+chr(10));print('packet',r,'fits',len(E),'tested',len(done),'time',time.monotonic()-tt,flush=True)
if __name__=='__main__':go(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]if len(sys.argv)>4 and sys.argv[4]!="-" else None,int(sys.argv[5]) if len(sys.argv)>5 else 16)
