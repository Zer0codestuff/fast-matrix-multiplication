#!/usr/bin/env python3
"""Exact finite tests of the fixed-chart projection proof's local algebra."""
from itertools import product
from random import Random
import numpy as np
from mod_exact import rank,P,act
from decoder_replay import target,randmat

def transpose_fixed_test(n,p,exhaustive,count=1000):
    d=n*n;I=np.eye(d,dtype=np.int64);E=I.reshape(d,n,n)
    R=Random(46998)
    if exhaustive:
        G=[A for v in product(range(p),repeat=d)
              if rank(A:=np.array(v,dtype=np.int64).reshape(n,n),p)==n]
        pairs=product(G,repeat=2)
    else:
        pairs=((randmat(n,R,p),randmat(n,R,p))for _ in range(count))
    m=d;ct=0
    for A,B in pairs:
        Z=(A@E.transpose(0,2,1)@B).reshape(d,d)-I
        q=rank(Z,p);assert q>=n*(n-1)//2
        m=min(m,q);ct+=1
    print('transpose-sandwich fixed-space exact',n,p,ct,'min difference rank',m,flush=True)

def junction_projection_test(n,p,count=20):
    d=n*n;I=np.eye(d,dtype=np.int64);T=target(n);R=Random(23245)
    for i in range(count):
        s=1+i%(n-1)
        S=(randmat(n,R,p)[:,:s]@randmat(n,R,p)[:s])%p
        J=np.kron(np.eye(n,dtype=np.int64),S.T)%p
        D=act(T,[J.T,I,I],p)
        W=randmat(d,R,p)[:d-(n-1)]
        Z=np.tensordot(D,W.T,axes=(2,0))%p
        assert rank(Z.reshape(d,-1),p)==n*s
        assert rank(Z.transpose(1,0,2).reshape(d,-1),p)==n*s
    print('nonzero one-junction full opposing margins after quotient',n,p,count,flush=True)

if __name__=='__main__':
    transpose_fixed_test(3,2,True)
    transpose_fixed_test(3,3,False,3000)
    transpose_fixed_test(4,P,False,1000)
    for n in (3,4,8):
        for p in (2,251):junction_projection_test(n,p)

