#!/usr/bin/env python3
"""Check sharp Koszul/minor screens before chasing a 20-product packet."""
from itertools import combinations
from math import comb
from random import Random
from mod_exact import P,rank
from triple_packet import packet
import numpy as np

def koszul(A,k):
    a,b,c=A.shape
    L=list(combinations(range(a),k)); R=list(combinations(range(a),k+1))
    I={s:i for i,s in enumerate(R)}
    Y=np.zeros((len(R)*c,len(L)*b),dtype=np.int64)
    for j,J in enumerate(L):
        for u in range(a):
            if u in J:continue
            K=tuple(sorted(J+(u,)));i=I[K]
            Y[i*c:(i+1)*c,j*b:(j+1)*b]+=(-1)**K.index(u)*A[u].T
    return rank(Y)
def target():
    A,B,C=[np.array([t[i]for t in packet()],dtype=np.int64)for i in range(3)]
    return np.einsum('si,sj,sk->ijk',A,B,C)
if __name__=='__main__':
    A=target();r=Random(62027)
    for j in range(3):
        F=np.moveaxis(A,j,0);d,b,c=F.shape
        best=(0,0,0)
        for a,k in product_:=[]:pass
        for a in range(3,d+1):
            for k in range(1,a-1):
                p=comb(a-1,k)
                if min(b*comb(a,k),c*comb(a,k+1))/p<=19:continue
                U=np.array([[r.randrange(P)for _ in range(d)]for _ in range(a)],dtype=np.int64)
                F0=(U@F.reshape(d,-1)%P).reshape(a,b,c)
                z=koszul(F0,k)
                print(j,a,k,z,p,(z+p-1)//p,flush=True)
