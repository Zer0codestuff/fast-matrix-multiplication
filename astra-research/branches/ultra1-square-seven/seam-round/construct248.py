#!/usr/bin/env python3
"""Standalone integer 7×7 matrix multiplication in 248 split products."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
# Standard seven scalar products, with output in trace (C-transposed) order.
S2=(
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)

def transpose(a):
    return [list(z) for z in zip(*a)]

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))

def mm(a,b):
    return [[dot(x,y) for y in zip(*b)] for x in a]

def inverse(a):
    n=len(a)
    M=[[Fraction(x)for x in row]+[Fraction(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        k=next(i for i in range(j,n)if M[i][j])
        M[k],M[j]=M[j],M[k]
        v=M[j][j];M[j]=[x/v for x in M[j]]
        for k in range(n):
            if k!=j:
                z=M[k][j];M[k]=[u-z*v for u,v in zip(M[k],M[j])]
    a=[t[n:]for t in M]
    assert all(x.denominator==1 for r in a for x in r)
    return [[int(x)for x in r]for r in a]

def core_kron(v,w):
    a=[0]*16
    for i,j,r,c in product(range(2),repeat=4):
        a[(2*i+r)*4+2*j+c]=v[2*i+j]*w[2*r+c]
    return a

def matrix(v):
    return [list(v[k:k+4])for k in range(0,16,4)]

def flat(v):
    return [a for w in v for a in w]

def densify(v,n):
    r=[0]*n
    for i,x in v:r[i]=x
    return r

def exact(T,m,n,p,hole=None):
    c=[0]*(m*n*n*p*p*m)
    for t in T:
        X=[[ (i,u)for i,u in enumerate(v)if u]for v in t]
        for (i,u),(j,v),(k,w) in product(*X):
            c[(i*n*p+j)*p*m+k]+=u*v*w
    for i,j,k in product(range(m),range(n),range(p)):
        if hole!=(j,k):c[((i*n+j)*n*p+j*p+k)*p*m+k*m+i]-=1
    assert all(x==0 for x in c)

def embed(t,F):
    return tuple([dot(a,z) for z in zip(*M)]for a,M in zip(t,F))

def multiple(a,b):
    j=next(i for i,x in enumerate(b)if x)
    if a[j]%b[j]:return None
    d=a[j]//b[j]
    return d if d and all(x==d*y for x,y in zip(a,b))else None

def build(data):
    G,Y,Z=data['gauges']
    Gi=inverse(G);Yi=transpose(inverse(Y));Zi=inverse(Z);Yt=transpose(Y)
    C=[]
    for t,u in product(S2,repeat=2):
        a,b,c=[matrix(core_kron(x,y))for x,y in zip(t,u)]
        a=flat(mm(mm(G,a),Yt))
        b=flat(mm(mm(Yi,b),Zi))
        c=flat(mm(mm(Z,c),Gi))
        C.append((a,b,c))
    exact(C,4,4,4)
    for a,b,c in C:b[15]=0
    exact(C,4,4,4,hole=(3,3))
    anchors=[tuple(densify(v,49)for v in t)for t in data['anchors']]
    seam=[tuple(densify(v,49)for v in t)for t in data['seam']]
    active=[];masked=[]
    for j,F0 in enumerate(data['embeddings']):
        E=[[densify(u,49)for u in m]for m in F0]
        align=[]
        for i,(a,b,c) in enumerate(C):
            a,b,c=embed((a,b[:15],c),E)
            assigned=[]
            for h,(v,w,z) in enumerate(seam):
                m,n=multiple(a,v),multiple(c,z)
                if m is not None and n is not None:
                    assigned.append(h)
                    for k,u in enumerate(b):w[k]+=m*n*u
            assert len(assigned)<=1
            if assigned:align.append(i)
            elif any(b):active.append((a,b,c))
        masked.append(align)
    assert masked==[data['masked_gate_indices_zero_based']]*2
    assert [len(anchors),len(active),len(seam)]==[154,90,4]
    T=anchors+active+seam
    assert all(any(v) and all(isinstance(x,int) for x in v)for q in T for v in q)
    exact(T,7,7,7)
    return T

def save(T,f):
    with open(f,'w')as g:
        print('FMMQ1',7,7,7,len(T),file=g)
        for row in T:
            R=[1,1]
            for a in row:
                p=[(i,x)for i,x in enumerate(a)if x]
                R.extend([len(p),*(k for j in p for k in j)])
            print(*R,file=g)

if __name__=='__main__':
    data=json.loads((HERE/'integer248-data.json').read_text())
    T=build(data)
    f=sys.argv[1]if len(sys.argv)>1 else HERE/'7x7x7_m248_Z_standalone.fmm'
    save(T,f)
    print(f'Constructed {len(T)} integer products; all {7**6:,} Brent coefficients verified exactly.')
