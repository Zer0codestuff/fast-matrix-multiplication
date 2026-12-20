#!/usr/bin/env python3
"""A deterministic coefficientwise decoder for the repeated-matrix code."""
from itertools import product
from random import Random
import numpy as np
from mod_exact import P,rank,gcd,deriv
from decoder_replay import randmat
import two_low_replay as two

def characteristic(X,p):
    # Faddeev-LeVerrier, descending coefficients; characteristic > size.
    n=len(X)
    assert p>n
    I=np.eye(n,dtype=np.int64)
    M=I.copy();cs=[1]
    for k in range(1,n+1):
        M=X@M%p
        c=-int(np.trace(M))*pow(k,-1,p)%p
        cs.append(c)
        M=(M+c*I)%p
    return cs[::-1]

def repeated_spectral(Z,n,r,_ignore,p=P):
    if not 2*r<n or not p>n:raise ValueError('outside validated field or unique radius')
    M=np.zeros((n,n),dtype=np.int64)
    for i,j in product(range(n),repeat=2):
        X=Z[i::n,j::n]
        f=characteristic(X,p)
        g=f
        for k in range(1,n-r):
            f=deriv(f,p);g=gcd(g,f,p)
            if len(g)<2:return None
        e=len(g)-1
        z=-g[-2]*pow(e,-1,p)%p
        M[i,j]=z
    if rank(Z-np.kron(np.eye(n,dtype=np.int64),M),p)>r:return None
    return M,1,r

def validate(R,p=P):
    for n,r in ((3,1),(4,1),(5,2),(8,3),(9,4),(12,5)):
        for t in range(12):
            M=randmat(n,R,p)
            E=np.array([[R.randrange(p) for _ in range(r)]for _ in range(n*n)],dtype=np.int64)
            F=np.array([[R.randrange(p) for _ in range(n*n)]for _ in range(r)],dtype=np.int64)
            Z=(np.kron(np.eye(n,dtype=np.int64),M)+E@F)%p
            W=repeated_spectral(Z,n,r,None,p)
            assert W is not None and np.array_equal(W[0],M)
        print('deterministic repeated-matrix exact',n,r,12,flush=True)
    # A specific n=5 cross compression has a nonsemisimple actual error.
    # This rejects methods requiring the repeated eigenvalue to be split simple.
    n=5;M=np.arange(n*n,dtype=np.int64).reshape(n,n)
    Z=np.kron(np.eye(n,dtype=np.int64),M)
    Z[0,5]+=1;Z[5,10]+=1
    assert rank(Z-np.kron(np.eye(n,dtype=np.int64),M),p)==2
    assert np.array_equal(repeated_spectral(Z,n,2,None,p)[0],M)
    print('nonsemisimple same-eigenvalue corruption exact',flush=True)

if __name__=='__main__':
    R=Random(6133204)
    validate(R)
    two.repeated_decode=repeated_spectral
    two.full_test(116097)
    for n,r in ((5,2),(8,3),(9,4)):
        two.known_test(n,r,R)

