"""Exact specialization ranks of LITA when 1/2/3 argument matrices have no diagonal."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
from math import gcd,lcm
import sys,json
from five_cut_transport import construct,ROOT,HERE

M=construct.read_lita(ROOT/'.local/ref/lita.py')


def data(n):
    g=M._Lift(n);R=[]
    for X in (M._triangles,M._ordinary_edges,M._boundary_edges,M._center):
        for A in X(g):R.append(tuple(A))
    assert len(R)==M.lita_rank(n)
    return R

def profile(n,A,block,mask):
    d=n//2
    def no(i):
        u,v=divmod(i,n)
        if block=='one':return u==v
        if block=='paired':return u%d==v%d
        if block=='halves':return u//d==v//d
        raise AssertionError(block)
    excluded={i for i in range(n*n) if no(i)};C=[];deaths=Counter()
    for j in range(3):
        apply=j in mask;V=[]
        for E in A:
            x=E[j];T=[(i,u) for i,u in sorted(x.numerators.items()) if not apply or i not in excluded]
            if not T:V.append(None);deaths[j]+=1;continue
            h=gcd(*(a for i,a in T));h=h if T[0][1]>0 else -h
            V.append((F(h,x.denominator),tuple((i,k//h) for i,k in T)))
        C.append(V)
    W=[]
    for E in zip(*C):
        if any(e is None for e in E):continue
        w=F(1);J=[]
        for x,V in E:w*=x;J.append(V)
        W.append((w,tuple(J)))
    n0=len(W);last=0;counts=[]
    while last!=len(W):
        last=len(W)
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3;G=defaultdict(list)
            for i,(w,F0) in enumerate(W):G[F0[a],F0[b]].append(i)
            if len(G)==len(W):continue
            K=[]
            for (p,q),ids in G.items():
                if len(ids)==1:K.append(W[ids[0]]);continue
                V=defaultdict(F)
                for i in ids:
                    w,U=W[i]
                    for h,g in U[j]:V[h]+=w*g
                T=[(i,x) for i,x in sorted(V.items()) if x]
                if not T:continue
                d=lcm(*(x.denominator for i,x in T));T=[(i,int(x*d)) for i,x in T];h=gcd(*(x for i,x in T));h=h if T[0][1]>0 else -h
                E=[None,None,None];E[a],E[b],E[j]=p,q,tuple((i,x//h) for i,x in T);K.append((F(h,d),tuple(E)))
            counts.append((j,len(W)-len(K)));W=K
    return dict(block=block,mask=mask,products_pre_group=n0,products=len(W),deaths=dict(deaths),phase_group_savings=counts)

def rebase(n,A):
    p,q=construct.basis(n//2);P=[[ (j,int(v)) for j,v in enumerate(r) if v] for r in p];Q=[[(j,int(v)) for j,v in enumerate(r) if v] for r in q]
    V=[]
    for E in A:
        H=[]
        for x in E:
            y=defaultdict(int)
            for i,z in x.numerators.items():
                a,b=divmod(i,n)
                for (u,p0),(v,q0) in product(P[a],Q[b]):y[u*n+v]+=z*p0*q0
            H.append(M._Form({i:h for i,h in y.items() if h},x.denominator))
        V.append(tuple(H))
    return V

def run(n,switch,variant):
    start=perf_counter();D=data(n);out=[]
    if variant=='adapt':D=rebase(n,D)
    for block in (['one','paired'] if switch=='both' else [switch]):
        for mask in ([0],[0,1],[0,1,2]):
            r=profile(n,D,block,mask);out.append(r);print(n,r,'secs',round(perf_counter()-start,1),flush=True)
    (HERE/f'E33-LITA-diagonal-profile-n{n}-{variant}.json').write_text(json.dumps(dict(n=n,base_rank=len(D),profiles=out),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'both',sys.argv[3] if len(sys.argv)>3 else 'raw')
