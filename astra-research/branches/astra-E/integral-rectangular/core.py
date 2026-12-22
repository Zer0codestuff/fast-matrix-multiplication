#!/usr/bin/env python3
"""Read-only local catalogue and exact D1069 ordinary integer expansion."""
import json,re,hashlib,itertools
from pathlib import Path
import numpy as np
from collections import defaultdict
HERE=Path(__file__).resolve().parent
CAT=HERE.parents[3]/'.local/ref/renew/solven.json'
D=HERE.parents[1]/'astra-D'
S=D/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
SH='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
assert hashlib.sha256(S.read_bytes()).hexdigest()==SH
S0=json.loads(S.read_text())['slot_factors']
def sh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load():
    data=json.loads(CAT.read_text())['schemes']
    return [r for r in data if 'Z'in r.get('fields',[]) and r.get('commutative') is not True and r.get('format') and len(r['format'])==3]
def dims(a):m,n,p=a;return [(m,n),(n,p),(m,p)]
def valid(A,s):
    m,n,p=s
    A=[x.reshape(len(x),-1)for x in A]
    assert all(len(x)==len(A[0])for x in A)
    assert sum(int(x)*int(y)*int(z)for x,y,z in zip(*[np.max(abs(x),axis=1)for x in A]))<2**62
    acc=np.einsum('ti,tj,tk->ijk',*A).reshape(m,n,n,p,m,p)
    z=np.zeros_like(acc)
    for i,j,k in itertools.product(range(m),range(n),range(p)):z[i,j,j,k,i,k]=1
    assert np.array_equal(acc,z),np.count_nonzero(acc-z)
    return z.size
def parse(x):
    s=tuple(x['format']);r=x['rank'];L=x.get('multiplications',[]);O=x.get('elements',[])
    if max(s)>9 or len(L)!=r:return
    q=dims(s)
    def loadleg(a,Z,p):
        a=a.replace(' ','')
        t=list(re.finditer(r'([+-]?)([0-9]*)'+p+r'([1-9])([1-9])',a))
        assert ''.join(z.group(0)for z in t)==a
        for z in t:
            s,v,i,j=z.groups();Z[int(i)-1,int(j)-1]+=(-1 if s=='-'else 1)*(int(v)if v else 1)
    D0=[np.zeros((r,*uv),dtype=np.int64)for uv in q]
    for i,p in enumerate(L):
        z=re.fullmatch(r'm(\d+) = \((.*)\)\s*\*\s*\((.*)\)',p)
        if z is None:return
        j,a,b=z.groups();assert int(j)==i+1
        loadleg(a,D0[0][i],'a');loadleg(b,D0[1][i],'b')
    for p in O:
        z=re.fullmatch(r'c([1-9])([1-9]) = (.*)',p)
        if z is None:return
        i,j,t=z.groups();t=t.replace(' ','')
        vv=list(re.finditer(r'([+-]?)(\d*)m(\d+)',t))
        assert ''.join(z.group(0)for z in vv)==t
        for z in vv:
            a,b,c=z.groups()
            D0[2][int(c)-1,int(i)-1,int(j)-1]+=(-1 if a=='-'else 1)*(int(b)if b else 1)
    if not all(np.any(z.reshape(r,-1),axis=1).all()for z in D0):return
    valid(D0,s)
    return D0
def classic(s):
    D0=[[]for _ in range(3)]
    for i,j,k in itertools.product(*[range(x)for x in s]):
        for a,(x,y) in enumerate(((i,j),(j,k),(i,k))):
            Z=np.zeros(dims(s)[a],dtype=np.int64);Z[x,y]=1;D0[a].append(Z)
    return list(map(np.array,D0))
def cyc(Z,rot):
    # In trace order X_=A^*,Y_=B^*,Z_=C, cyclic rotation preserves contraction on index coefficients.
    seq=[Z[0],Z[1],Z[2].transpose(0,2,1)];M=seq[rot:]+seq[:rot]
    return [M[0],M[1],M[2].transpose(0,2,1)]
def rev(Z):
    # Transpose identity (A B)^t = B^t A^t at scalar coefficient level. Compose
    # transformed coefficient arrays, then still multiply ordered local input A before B.
    A,B,C=[x.transpose(0,2,1)for x in Z]
    return [B,A,C]
def orient(Z,s,t):
    for Y in (Z,rev(Z)):
        for i in range(3):
            X=cyc(Y,i)
            w=(X[0].shape[1],X[0].shape[2],X[1].shape[2])
            if w==tuple(t):return X
    assert False,(s,t)

def companions(k,a,style):
    if k==1:
        assert a==1
        return np.array([[1 if style==0 else -1]],dtype=np.int64)
    # Allowed 2x2 companion all four N(x)=±1,N(x-1)=±1 types.
    catalog=[[[0,1],[1,1]],[[0,-1],[1,1]],[[0,1],[1,-1]],[[0,-1],[1,3]]]
    X=np.array(catalog[style],dtype=np.int64)
    J=np.array([[0,0,1],[1,0,1],[0,1,0]],dtype=np.int64)
    R=np.zeros((k,k),dtype=np.int64)
    for j in range(k//2-(k%2)):R[2*j:2*j+2,2*j:2*j+2]=X
    if k%2:R[-3:,-3:]=J
    return R
def ip(x):
    y=np.rint(np.linalg.inv(x)).astype('int64');assert np.array_equal(y@x,np.eye(len(x)));return y
def expanded(s,Z,styles=(0,0,0),with_maps=False):
    m,n,p=s
    T=[companions(k,b,t)for b,(k,t)in enumerate(zip(s,styles))]
    Ti=[ip(k)for k in T];Ui=[ip(k-np.eye(len(k),dtype=np.int64))if a!=1 else None for a,k in enumerate(T)]
    from functools import lru_cache
    @lru_cache(None)
    def power(i,k,b,c):
        assert min(k,b,c)>=0
        y=np.linalg.matrix_power(T[i],k)@np.linalg.matrix_power(Ti[i],b)
        return y@np.linalg.matrix_power(Ui[i],c)if c else y
    F=[[]for _ in range(3)];allmaps=[[]for _ in range(3)]
    for h,O in enumerate(S0):
        for a,items in enumerate(O):
            b=(a+1)%3;r,c=dims(s)[a]
            V=np.zeros((r*c,4*r,4*c),dtype='int64')
            for k,(e,L) in enumerate(items):
                i,j0=divmod(k,4)
                for z,w in L:
                    J=power(a,z[a],*e[2*a:2*a+2]);K=power(b,z[b],*e[2*b:2*b+2])
                    if a==2:x,y=j0,i;P=np.kron(K.T,J)
                    else:x,y=i,j0;P=np.kron(J,K.T)
                    V[:,r*x:r*x+r,c*y:c*y+c]+=w*P.reshape(r*c,r,c)
            U0=V.reshape(r*c,16*r*c)
            z0=Z[a].reshape(len(Z[a]),r*c)
            allmaps[a].append((U0,z0))
            U=z0@U0
            F[a].append(U.reshape(len(Z[a]),4*r,4*c))
    Q=[np.concatenate(a)for a in F]
    return (Q,allmaps) if with_maps else Q

def count(A):
    return int(np.logical_and.reduce([np.any(Z,axis=(1,2))for Z in A]).sum())
def compress(A):
    # Move the signed integer contents from two fixed primitive legs into
    # the remaining leg, then collect all equal dyads exactly over Z.
    H=[z.shape[1:]for z in A]
    A=[v.reshape(len(v),-1).copy()for v in A]
    def norm(v):
        g=np.gcd.reduce(abs(v),axis=1)
        j=np.argmax(v!=0,axis=1)
        g=np.where(v[np.arange(len(v)),j]<0,-g,g)
        return v//g[:,None],g
    change=True
    while change:
        n=len(A[0])
        for i in range(3):
            y=(i+1)%3;z=(i+2)%3
            valid=np.logical_and.reduce([np.any(v,axis=1)for v in A])
            A=[v[valid]for v in A]
            U,w=norm(A[y]);V,t=norm(A[z])
            xy=np.ascontiguousarray(np.concatenate([U,V],axis=1))
            R=xy.view(np.dtype((np.void,xy.dtype.itemsize*xy.shape[1]))).reshape(-1)
            _,rep,idx=np.unique(R,return_index=True,return_inverse=True)
            M=np.zeros((len(rep),A[i].shape[1]),dtype=np.int64)
            np.add.at(M,idx,A[i]*(w*t)[:,None])
            A[i],A[y],A[z]=M,U[rep],V[rep]
        change=len(A[0])<n
    return [v.reshape(len(v),*sh)for v,sh in zip(A,H)]
