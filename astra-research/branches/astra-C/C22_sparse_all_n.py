"""Sparse exact six-coordinate restriction for every even size admitting the pivots."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import math,gzip,json,sys
from pathlib import Path
from C22_six_cut_parametric import gauge_pivots,labels
from lita_multi_cut import ref
from lita_exact_block_rank import BASE,OLD,normalize,add,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from construct import square_terms,basis,scaled_inverse
import numpy as np

def first_pivots(n):
    d=n//2;A=labels(d);E=lambda i,j,k: A['E',i,j,k];B=lambda i,k: A['B',i,k];T=lambda i,j,k,z: A['T',i,j,k,z]
    L=[E(0,2,0)]+[E(2,j,k) for j in range(d) if j!=2 for k in (0,4)]+[B(2,12)]
    R=[E(j,2,k) for j in range(d) if j!=2 for k in (2,5)]+[E(2,0,7),B(2,13)]
    L1=[E(0,3,0),T(0,2,3,5),E(3,0,0),T(0,2,3,2),E(3,0,4),E(3,1,0),T(1,2,3,2)]+[x for j in range(4,d) for x in (E(3,j,0),T(2,3,j,1))]+[T(0,3,d,0)]
    R1=[E(j,3,2) for j in range(d) if j!=3]+[T(0,2,3,4),T(0,2,3,0),T(0,2,3,1),T(1,2,3,4)]+[T(2,3,j,4) for j in range(4,d+1)]
    assert len(L)==len(R)==len(L1)==len(R1)==n
    return L+L1,R+R1

def native_terms(n,ids=None):
    if ids is None:yield from square_terms(ref,n);return
    d=n//2;A={v:k for k,v in labels(d).items()};L=ref._Lift(n);Y=L.entry;H=L.half_sum;g=L.g
    from itertools import permutations
    from functools import lru_cache
    @lru_cache(None)
    def tri(vertices):
        W=[]
        for i,j,k in permutations(vertices):
            wi,wj,wk=map(L.weight,(i,j,k))
            for b,a,c,sgn in ((0,2,1,1),(3,1,2,-1)):
                x,y,z=Y(b,i,j),Y(b,j,k),Y(b,k,i)
                if i<j<k or i>j>k:
                    F0=x+y+z;W.append((wi*F0,wj*F0,sgn*wk*F0))
                W.append((wi*(Y(a,j,k)+Y(c,k,i)-x),wj*(Y(a,i,j)+Y(c,j,k)-z),sgn*wk*(Y(a,k,i)+Y(c,i,j)-y)))
        assert len(W)==16
        return W
    @lru_cache(None)
    def edge(i,j):
        a,b,c,z=(Y(k,i,j) for k in range(4));ap,bp,cp,dp=(Y(k,j,i) for k in range(4));ui,uj=Y(1,i,i)+g,Y(1,j,j)+g;pi=b+cp-g;W=[]
        W.extend(ref._cyclic(-c-z,b+z,2*(dp+g-H(3,i,j))))
        if pi:W.extend(ref._cyclic(c+z,pi,bp+dp+a+c+ui))
        W.extend(ref._cyclic(a+c,2*(ap+g-H(0,i,j)),a+b))
        if pi:W.extend(ref._cyclic(-a-c,ap+bp+c+z+uj,pi))
        return W
    W=None
    for k in ids:
        q=A[k];
        if q[0]=='T':T=tri(q[1:4])[q[-1]]
        elif q[0]=='E':T=edge(*q[1:3])[q[-1]]
        elif q[0]=='B':
            if W is None:W=list(ref._boundary_edges(L))
            T=W[26*q[1]+q[2]]
        else:raise ValueError(q)
        yield [(x.numerators,x.denominator) for x in T]

def transformed(n,ids=None):
    p,q=basis(n//2);rowP=[[(i,int(z)) for i,z in enumerate(r) if z] for r in p];rowQ=[[(i,int(z)) for i,z in enumerate(r) if z] for r in q];
    def move_form(f):
        H={}
        for k,z in f.items():
            i,j=divmod(k,n)
            for (u,s),(v,t) in product(rowP[i],rowQ[j]):
                k0=u*n+v;z0=H.get(k0,0)+s*t*z
                if z0:H[k0]=z0
                elif k0 in H:del H[k0]
        return H
    for term in native_terms(n,ids):
        U=[];w=F(1)
        for f,den in term:
            h=math.gcd(*f.values());w*=F(h,den);U.append(move_form({i:z//h for i,z in f.items()}));
        yield w,U

def run(n,joint=2):
    d=n//2;A=labels(d);L,R=first_pivots(n);F0,G=gauge_pivots(d);G[2]=A['T',0,2,d,9];F0[3]=A['T',0,1,3,4];L+=G;R+=F0
    if joint>=1:R[3*n-1]=A['T',0,2,d,2]
    if joint>=2:R[n-1]=A['T',0,2,d,4]
    if joint>=3:R[2*n+6]=A['T',0,1,2,3]
    rs=[d+2,d+3,d];cs=[2,3,0];live=[i for i in range(n) if i not in rs+cs];m=len(live);assert m==n-6
    K={i:j for j,i in enumerate(live)};M=[{i:j for j,i in enumerate(ss)} for ss in (rs,cs)];
    def coordinates(u,ax):
        live_terms={};free_terms={};J=M[ax]
        for j,c in u.items():
            a,b=divmod(j,n)
            if ax==1:a,b=b,a
            if a in K:live_terms[K[a]*n+b]=c
            elif a in J:free_terms[J[a]*n+b]=c
        return live_terms,free_terms
    t0={0:{},1:{}};want=[set(L),set(R)]
    ids=sorted(want[0]|want[1])
    for i,(_,X) in zip(ids,transformed(n,ids)):
        for ax in (0,1):
            if i in want[ax]:t0[ax][i]=coordinates(X[ax*2],ax)
    assert len(t0[0])==len(t0[1])==3*n
    gauges=[]
    for ax,P in enumerate((L,R)):
        B=np.zeros((len(P),len(P)),dtype=np.int64)
        for j,i in enumerate(P):
            for k,v in t0[ax][i][1].items():B[j,k]=v
        den,inv=scaled_inverse(B);J=[{} for _ in P]
        for j,a in enumerate(inv):
            for k in np.flatnonzero(a):add(J[j],t0[ax][P[k]][0],int(a[k]))
        gauges.append((den,J))
    def form(X,ax):
        D,R=coordinates(X,ax);den,J=gauges[ax];F0={k:den*v for k,v in D.items()}
        for i,v in R.items():add(F0,J[i],-v)
        if ax==1:F0={(i%n)*m+(i//n):v for i,v in F0.items()}
        b,w=normalize(F0);return b,w/den
    D=[];ids={};Z=[];bord=[r for r in (0,2,3)];wanted={A['B',r,j] for r in bord for j in [14,16,15,23,0]};raw=0;miss=0
    for i,(w,X) in enumerate(transformed(n)):
        a,wa=form(X[0],0)
        if not wa:continue
        c,wc=form(X[2],1)
        if not wc:continue
        b,wb=normalize(X[1]);assert wb;z=(w*wa*wb*wc,a,b,c)
        raw+=1
        if i in wanted:ids[i]=z
        else:D.append(z)
    Q=[];steps=[]
    for r in bord:
        I=[A['B',r,j] for j in [14,16,15,23,0]];T=[ids[j] for j in I if j in ids];
        if len(T)!=5:Q.extend(T);steps.append([r,'missing',len(T)]);continue
        U=[(w,c,a,b) for w,a,b,c in T];Y,l,st=run_pencil(U);steps.append([r,l,st]);
        if Y:
            assert tensor(U)==tensor(Y)
            Q.extend((w,a,b,c) for w,c,a,b in Y)
        else:Q.extend(T)
    # Maintain source-id order for untouched rows. The patch rows go last.
    D.extend(Q);out=BASE/f'{m}x{n}x{n}_m{len(D)}_C22_sparse_k{joint}_Q.txt.gz';
    if not out.exists():write(out,(m,n,n),D)
    log=dict(n=n,joint=joint,raw=raw,rank=len(D),output=out.name,steps=steps,pivots=[L,R],rows=rs,cols=cs)
    (BASE/f'C-FMM-26-sparse-n{n}-k{joint}.json').write_text(json.dumps(log,indent=2)+'\n');print({k:v for k,v in log.items() if k!='pivots'},flush=True)

if __name__=='__main__':
    for n in sys.argv[2:]:run(int(n),int(sys.argv[1]))
