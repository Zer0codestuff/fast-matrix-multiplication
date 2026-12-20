#!/usr/bin/env python3
"""Try the triple Strassen target as an exact nonrectangular restriction of 4-square."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import gcd,lcm
from collections import Counter
import json
import numpy as np
from triple_packet import C,packet,check
from seed import read,S,outer,coords,MM
from mod_exact import P

maps=(
 np.array([[1,0,1,0],[0,1,0,0]],dtype=np.int64),
 np.array([[1,0,0,0],[0,0,1,0],[0,1,0,1]],dtype=np.int64),
 np.array([[0,1,0,0],[1,-1,0,0],[0,0,1,0]],dtype=np.int64))
blocks=np.array([[4*(2*i+k)+2*j+l for k,l in product(range(2),repeat=2)] for i,j in product(range(2),repeat=2)])
def inv(A):
    a,b,c,d=map(int,A.ravel());return np.array([[d,-b],[-c,a]],dtype=object)*Q(1,a*d-b*c)
def coarseg(G,exact):
    H=[inv(A) for A in G]
    T=[]
    for a in range(3):
        v=[]
        for i,j in product(range(2),repeat=2):
            E=np.zeros((2,2),dtype=np.int64);E[i,j]=1
            X=(H[a]@E@G[(a+1)%3]).ravel()
            v.append(X)
        M=maps[a]@np.array(v,dtype=object).T
        if not exact:
            M=np.array([[int(x.numerator)*pow(int(x.denominator),-1,P)%P for x in row] for row in M],dtype=np.int64)
        T.append(M)
    return T
def normalize(A):
    A=[Q(int(x.numerator),int(x.denominator))for x in A]
    j=next((x for x in A if x),None)
    if j is None:return
    return tuple(x/j for x in A),j
def exact(T,G):
    J={};M=coarseg(G,True)
    for w,*f in T:
        K=[];d=w
        for a in range(3):
            v=normalize((M[a]@np.array(f[a],dtype=object)[blocks]).ravel())
            if v is None:break
            K.append(v[0]);d*=v[1]
        else:
            t=tuple(K);J[t]=J.get(t,0)+d
    return [(v,*k)for k,v in J.items()if v]
def modzero(T,G):
    M=coarseg(G,False); K=[];w=T[0];live=np.ones(len(w),dtype=bool)
    for a in range(3):
        V=(M[a]@T[a+1])%P
        live &= np.any(V.reshape(len(w),-1),axis=1)
        K.append(V.reshape(len(w),-1))
    R={}
    for i in np.flatnonzero(live):
        z=int(w[i]);K0=[]
        for V in K:
            v=V[i];j=int(v[np.flatnonzero(v)[0]]);z=z*j%P
            K0.append((v*pow(j,-1,P)%P).astype(np.uint8).tobytes())
        q=b''.join(K0);R[q]=(R.get(q,0)+z)%P
    return sum(bool(k)for k in R.values())
def data(T):
    # For each term, permute all entries of a physical 4x4 to its four coarse blocks.
    w=np.array([v.numerator*pow(v.denominator,-1,P)%P for v,*_ in T],dtype=np.int64)
    A=[np.array([t[i+1]for t in T],dtype=np.int64)[:,blocks]%P for i in range(3)]
    return [w,*A]
def verify(T):
    Z=np.zeros(8*12*12,dtype=object)
    for w,*F in T:
        for (i,u),(j,v),(k,z) in product(*[[(j,x)for j,x in enumerate(f)if x]for f in F]):
            Z[(i*12+j)*12+k]+=w*u*v*z
    P0=np.einsum('si,sj,sk->ijk',*[np.array([t[i]for t in packet()],dtype=np.int64)for i in range(3)]).ravel()
    assert all(x==int(y)for x,y in zip(Z,P0,strict=True))
def run(seed,count):
    import glob
    r=Random(seed); H=[]
    for f in sorted(C.parent.rglob('4x4x4_m48*.txt.gz')):
        try:n,T=read(f)
        except Exception:continue
        if n==4 and len(T)==48:H.append((f,T,data(T)))
    T=outer(S(),S(),2,2);H.append((C/'strassen-square',T,data(T)))
    G0=[np.eye(2,dtype=np.int64)]*3
    verify(exact(H[-1][1],G0));verify(exact(H[0][1],G0))

    best=100;n0=0;hits=[]
    for p,T,U in H:
        w=modzero(U,G0)
        if w<best:best=w;print('identity',p.name,w,flush=True)
        if w<=20:
            V=exact(T,G0);verify(V);assert len(V)<=20
            hits.append((str(p),[A.tolist()for A in G0],len(V)))
    G=[np.array(v,dtype=np.int64).reshape(2,2)for v in product((-1,0,1),repeat=4)
       if next((x for x in v if x),-1)>0 and v[0]*v[3]!=v[1]*v[2]]
    for j in range(count):
        p,T,U=r.choice(H);F=r.choices(G,k=3);w=modzero(U,F)
        if w<best:best=w; print(j,p.name,'best',w,[A.tolist()for A in F],flush=True)
        if w<=20:
            V=exact(T,F)
            if len(V)>20:
                n0+=1;continue
            verify(V)
            o=C/f'triple-r{len(V)}-exact-oblique-{j}.json'
            o.write_text(json.dumps([[str(x[0]),*[list(map(str,g))for g in x[1:]]]for x in V])+'\n')
            print('ALL 1152 EXACT',o.name,flush=True)
            hits.append((str(p),[A.tolist()for A in F],len(V)));break
    print(len(H),'sources',count,'random coarse charts','best-mod',best,'false residue',n0,'exact hits',hits,flush=True)
if __name__=='__main__':run(*map(int,__import__('sys').argv[1:]))
