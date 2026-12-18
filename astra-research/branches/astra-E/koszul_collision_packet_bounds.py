"""Exact modular Koszul-flattening lower bounds for the surviving small packets."""
from collections import Counter
from itertools import permutations,combinations
from pathlib import Path
from time import perf_counter
import gzip,json,sys
import numpy as np
from merge_weighted_pairs_exact import load,read
from obstruction_collision_packet_ranks import fixed_basis
HERE=Path(__file__).resolve().parent
P=10000019


def rank(A):
    n,m=A.shape;k=0;R=A.copy()
    for i in range(m):
        u=np.flatnonzero(R[k:,i]);
        if not len(u):continue
        t=k+int(u[0]);R[[t,k]]=R[[k,t]];R[k,i:]=R[k,i:]*pow(int(R[k,i]),-1,P)%P
        if k+1<n:
            h=np.flatnonzero(R[k+1:,i])+k+1;R[h,i:]=(R[h,i:]-R[h,i,None]*R[k,i:])%P
        k+=1
        if k==n:break
    return k


def local_tensor(q):
    A=[fixed_basis(q,i)[0] for i in range(3)];dims=tuple(map(len,A));W=np.array([w.numerator*pow(w.denominator,-1,P)%P for w,_ in q]);T=np.zeros(dims,dtype=np.int64)
    for k in range(len(q)):
        H=np.multiply.outer(A[0][:,k],A[1][:,k])%P;T=(T+np.multiply.outer(H,A[2][:,k])%P*W[k])%P
    return T


def koszul(T,p):
    a,b,c=T.shape;J=list(combinations(range(a),p));K={U:i for i,U in enumerate(combinations(range(a),p+1))};X=np.zeros((len(K)*c,len(J)*b),dtype=np.int64)
    for k,S in enumerate(J):
        for i in range(a):
            if i in S:continue
            v=K[tuple(sorted(S+(i,)))];e=(-1)**sum(x<i for x in S)
            X[v*c:(v+1)*c,k*b:(k+1)*b]=(X[v*c:(v+1)*c,k*b:(k+1)*b]+e*T[i].T)%P
    return X


def witness(T,low,goal):
    from math import comb
    best=None
    for a,b,c in permutations(range(3)):
        H=T.transpose(a,b,c);f,g,h=H.shape
        for k in range(1,f-1):
            dim=(comb(f,k)*g,comb(f,k+1)*h)
            if min(dim)>500 or max(dim)>800:continue
            rr=comb(f-1,k);m=rank(koszul(H,k));bound=(m+rr-1)//rr
            if bound>low:
                low=bound;best=dict(order=(a,b,c),p=k,flattening_dim=dim,rank=m,rank_one_bound=rr)
                if low>=goal:return low,best
    return low,best


def run(p):
    F0=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-packet-rank-obstructions.json')));B=F0['not_eliminated'];ids={i for q in B for i in q['ids']};F={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F[i]=read(L)
    end=[];S=Counter();t0=perf_counter()
    for B0 in B:
        g=B0['ids'];T=local_tensor([F[k] for k in g]);v,rec=witness(T,B0['lower'],len(g));B0|=dict(koszul_lower=v,koszul_witness=rec);end.append(B0);S[(len(g),T.shape,v)]+=1
    print('packets',len(B),'seconds',round(perf_counter()-t0,1),flush=True)
    for (q,d,l),c in sorted(S.items()):print(q,d,l,c,flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')).write_text(json.dumps(end,indent=2))

if __name__=='__main__':run(sys.argv[1])
