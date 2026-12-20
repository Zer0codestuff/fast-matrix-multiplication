#!/usr/bin/env python3
"""Independent exact falsification checks of the local algebra in the hybrid distance."""
from itertools import product
import numpy as np
from mod_exact import rank
from decoder_replay import target

def all_matrices(n,p):
    return (np.array(x,dtype=np.int64).reshape(n,n) for x in product(range(p),repeat=n*n))

def intertwiners(n,p):
    E=np.eye(n*n,dtype=np.int64).reshape(n*n,n,n)
    minima=[n*n+1]*(n+1)
    central=[n*n+1]*(n+1)
    seen=[0]*(n+1)
    for A in all_matrices(n,p):
        s=rank(A,p);seen[s]+=1
        L=(A@E-E.transpose(0,2,1)@A).reshape(n*n,n*n)
        k=rank(L,p);minima[s]=min(minima[s],k)
        if not np.array_equal(A,np.eye(n,dtype=np.int64)*A[0,0]):
            C=(A@E-E@A).reshape(n*n,n*n)
            m=rank(C,p);central[s]=min(central[s],m)
            assert m>=2*n-2,(A,m)
        if s>=2:assert k>=n,(A,k)
    print('all square matrices',n,p,'ranks',seen,'min transpose-codim',minima,
          'min nonscalar commuting codim',central,flush=True)

def sharp(n,p):
    T=target(n);d=n*n
    D=np.zeros_like(T);D[0]=T[1]
    M=np.zeros_like(T);M[:,0,:]=T[:,1,:]
    for W,m,s in ((D,1,n),(M,n,1)):
        assert rank(W.reshape(d,-1),p)==m
        # The global asserted direction cap follows from native shape.
        assert rank(W[0 if W is D else 0],p)<=s
        if W is D:assert rank(W[0],p)==s and not np.any(W[1:])
        if W is M:
            assert max(rank(A,p)for A in W)==s
            assert np.count_nonzero(W.sum(axis=(0,2)))==1
    print('literal hybrid sharp examples',n,p,'all',2*n**6,'coordinates',flush=True)

if __name__=='__main__':
    intertwiners(3,2)
    intertwiners(3,3)
    for n in (3,4,8):
        for p in (2,251):sharp(n,p)

