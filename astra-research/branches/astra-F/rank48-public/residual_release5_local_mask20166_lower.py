#!/usr/bin/env python3
'''Independent lower-bound tests for the one eight-native subset surviving the pencil dictionary.''' 
from pathlib import Path
from itertools import product,combinations
from random import Random
import json,sys
from residual_rank17_subset_search import analyse,system,solve,rank,D
from residual_structure import xor_words
from math import comb

def ksz(X,k,p,U=None):
    m,n=(k+1)%3,(k+2)%3;A=[list(v) for v in zip(*X)];L=[system(W) for W in A]
    K=[[w for w,s in qq.values()] for qq in L];T=[[solve(system(u),x) for x in v] for u,v in zip(K,A)]
    a,b,c=len(K[k]),len(K[m]),len(K[n])
    if U is not None:T[k]=[sum((v&u).bit_count()%2<<j for j,u in enumerate(U)) for v in T[k]];a=len(U)
    W=[sum(1<<j for j in v) for v in combinations(range(a),p)];Y={sum(1<<j for j in v):i for i,v in enumerate(combinations(range(a),p+1))};Z=[0]*(b*len(W))
    for aa,bb,cc in zip(T[k],T[m],T[n]):
        for i,w in enumerate(W):
            v=aa&~w
            while v:
                s=v&-v;v^=s;j=Y[w|s];g=bb
                while g:
                    l=g&-g;g^=l;Z[b*i+(l.bit_length()-1)]^=cc<<(j*c)
    d=rank(Z);den=comb(a-1,p)
    return d,den,(d+den-1)//den

def main():
    Z0=list(map(int,(D/'residual_release5_hard_population_201.in').read_text().split()))[1:67];X=[tuple(Z0[i:i+3]) for i in range(0,len(Z0),3)];mask=20166
    I=[i for i in range(17) if mask>>i&1]+list(range(17,22));S=[X[i] for i in I];rng=Random(5139)
    print('full commutator scan',analyse(X,tuple(I),rng,2047),flush=True)
    best=0;H=[]
    for k in range(3):
        for p in (1,2,3,4):
            R=ksz(S,k,p);H.append([k,p,9,None,R]);best=max(best,R[2]);print('Koszul exact',k,p,9,R,flush=True)
        for a in (3,5,7):
            for i in range(80):
                U=rng.sample(range(1,512),a)
                if rank(U)!=a:continue
                R=ksz(S,k,a//2,U)
                if R[2]>best:best=R[2];print('new Koszul bound',k,a,U,R,flush=True);H.append([k,a//2,a,U,R])
                if best>=13:break
    print('final lower',best,'subset',I,flush=True)
    (D/'residual_release5_local_mask20166_lower.json').write_text(json.dumps({'native_mask':mask,'subset':I,'koszul':H,'lower':best},separators=(',',':'))+'\n')
if __name__=='__main__':main()
