"""Exact (prime field) Koszul flattenings of the isolated cut boundary."""
from itertools import combinations,product
from math import comb
from pathlib import Path
import sys,json
import numpy as np
from lita_exact_block_rank import read,BASE,OLD
from lita_pencil4 import chart_mat
p=65521

def rank(A):
    z=0
    for j in range(A.shape[1]):
        rows=np.flatnonzero(A[z:,j]);
        if not len(rows):continue
        k=int(rows[0])+z;A[[k,z]]=A[[z,k]]
        A[z]=(A[z]*pow(int(A[z,j]),-1,p))%p
        if z+1<len(A):A[z+1:]=(A[z+1:]-A[z+1:,[j]]*A[z])%p
        z+=1
        if z==len(A):return z
    return z

def koszul(T,s):
    a,b,c=T.shape;U=list(combinations(range(a),s));V={J:i for i,J in enumerate(combinations(range(a),s+1))};K=np.zeros((len(V)*c,len(U)*b),dtype=np.int64)
    for i,J in enumerate(U):
        J0=set(J)
        for k in range(a):
            if k in J0:continue
            j=V[tuple(sorted((*J,k)))];sg=(-1)**sum(x<k for x in J)
            K[j*c:(j+1)*c,i*b:(i+1)*b]+=sg*T[k].T
    K%=p;return rank(K),comb(a-1,s)

def check(n):
    d=n//2;R=(n**3+9*n*n+17*n)//3+4;s=(n-2,n,n);bb=R-16*d-1
    pth=OLD/'schemes'/f'{n-2}x{n}x{n}_m{bb}_Q.txt.gz'
    _,D=read(pth);first=bb-(26*d-58)-4;B=D[first:first+14];assert len(B)==14
    T,C=chart_mat(None,B);q=tuple(map(len,C));Z=np.array([[[int(x.numerator)*pow(x.denominator,-1,p)%p for x in r] for r in X] for X in T],dtype='int64')
    out=[]
    for a in range(3):
        S=Z.transpose(a,(a+1)%3,(a+2)%3)
        for j in range(min(3 if q[a]<=8 else 2,(q[a]-1)//2)+1):
            r,f=koszul(S,j);out.append((a,j,r,f,(r+f-1)//f))
    print(n,q,out,flush=True)
    return dict(n=n,dims=q,first=first,lower=max(t[-1] for t in out),cert=out)

if __name__=='__main__':
    res=[check(int(n)) for n in sys.argv[1:]]
    with (BASE/('C-FMM-18-boundary-koszul-p3-'+'-'.join(sys.argv[1:])+'.json')).open('x') as out:json.dump(res,out,indent=2);out.write('\n')
