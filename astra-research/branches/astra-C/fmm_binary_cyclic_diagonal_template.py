"""Enumerate the 28^4 binary diagonal maps on the unique Cartan four-wedge template."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from fmm_ballard_c4_involution import base

def bits(v):
    while v:
        t=v&-v;yield t.bit_length()-1;v-=t

def rankrows(L):
    P={}
    for x in L:
        while x:
            m=x.bit_length()-1
            if m not in P:P[m]=x;break
            x^=P[m]
    return len(P)

def nbits(Z):
    return sum(int(z)%2<<i for i,z in enumerate(Z.ravel()))

def quad(x,y,z,f):
    return (((x>>f)&(y>>f)&1)*z)^(((y>>f)&(z>>f)&1)*x)^(((z>>f)&(x>>f)&1)*y)

def diag_pack(L):
    return sum(x<<(9*i) for i,x in enumerate(L))

def map_rank(M,cut=9):
    mask=511
    P=[0]*9;r=0
    while M:
        x=M&mask;M>>=9
        while x:
            j=x.bit_length()-1;k=P[j]
            if not k:
                P[j]=x;r+=1
                if r>=cut:return r
                break
            x^=k
    return r

def independent_basis(X):
    V=sorted(set(x^y^z for x,y,z in product((0,X[0]),(0,X[1]),(0,X[2])))-{0})
    assert len(V)==7
    return [t for t in combinations(V,3) if t[0]^t[1]^t[2]]

def cartan_polar(lhs,x,y):
    # The trace pairing Z -> tr((xy+yx)Z), with x,y row-major.
    A=np.array([(x>>i)&1 for i in range(9)]).reshape(3,3)
    B=np.array([(y>>i)&1 for i in range(9)]).reshape(3,3)
    return nbits(((A@B+B@A)%2).T)

def quadpol(x,y,z,u,v):
    s=0
    for a,b,c in [(x,y,z),(y,z,x),(z,x,y)]:
        s^=(((a&u).bit_count()*(b&v).bit_count()+(b&u).bit_count()*(a&v).bit_count())&1)*c
    return s

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    _,R,_,_=base()
    U=[tuple(nbits(x) for x in Q) for Q in R[11:15]]
    assert len(U)==4 and all(rankrows(X)==3 for X in U)
    assert rankrows([x for X in U for x in X])==8
    for x,y in combinations([1<<j for j in range(9)],2):
        s=0
        for X in U:s^=quadpol(*X,x,y)
        assert s==cartan_polar(U,x,y)
    records=[];B=[]
    for X in U:
        vs=independent_basis(X)
        assert len(vs)==28
        M={diag_pack([quad(*v,f) for f in range(9)]):v for v in vs}
        B.append(M)
        records.append(dict(basis=X,possible_bases=28,distinct_linear_slices=len(M)))
    # E_{ij}^2+E_{ij} vanishes on i=j and is E_{ij} otherwise.
    F0=diag_pack([(0 if i==j else 1<<(3*j+i)) for i,j in product(range(3),repeat=2)])
    hist={};minimum=9;W=[];count=0
    for X in product(*B):
        Rm=F0^X[0]^X[1]^X[2]^X[3]
        q=map_rank(Rm)
        if q<minimum:minimum=q;W=[]
        if q==minimum and len(W)<8:W.append([B[i][k] for i,k in enumerate(X)])
        hist[q]=hist.get(q,0)+1;count+=1
    data=dict(template=records,count=count,rank_histogram=hist,minimum=minimum,minimum_witnesses=W)
    Path(a.out).write_text(json.dumps(data,indent=2));print(data)
