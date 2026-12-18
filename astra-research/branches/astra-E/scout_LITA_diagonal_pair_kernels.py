"""Marked orbital pair kernels for exact pinned LITA on one/three masked scalar diagonals."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import prod
import sys,json,hashlib
import numpy as np
from flint import nmod_mat
from scout_LITA_zero_diagonal_profiles import data,rebase,M
from five_cut_transport import HERE,labels
P=65521;MASK=(1<<64)-1

def name(a,d):return a if a in (0,1) else -1 if a==d else 2 if a==d-1 else a+1

def collapse(V,mark):
    seen={};s=3+mark
    return tuple(x if x<s else seen.setdefault(x,s+len(seen)) for x in V),len(seen)

def tag(T,d,k):
    t,V,b=T;V=tuple(name(x,d) for x in V);Q=[collapse(V[i:]+V[:i],k) for i in range(3)] if t=='triangle_cube' else [collapse(V,k)];w,m=min(Q);s=sum(i==w for i,k in Q)
    z=prod(d-3-k-i for i in range(m));assert z%s==0
    return (t,w,b[0]),z//s

def prepare(d,modes):
    n=2*d;start=perf_counter();D=rebase(n,data(n));A=[];K=[]
    for i,(l,E) in enumerate(zip(labels(d),D,strict=True)):
        G=[]
        for j,q in enumerate(E):
            X={u:int(w)%P for u,w in q.numerators.items() if w%P and (j not in modes or u//n!=u%n)};c=pow(q.denominator,-1,P)
            if not X:break
            G.append(tuple((k,w*c%P) for k,w in sorted(X.items())))
        if len(G)==3:A.append(G);K.append(l)
    print('shape',n,'modes',modes,'live',len(A),'construction seconds',round(perf_counter()-start,1),flush=True);return A,K

def rank(d,marks,j,Q):
    n=2*d;start=perf_counter();A,K=Q;G=defaultdict(list)
    for i,T in enumerate(K):G[tag(T,d,marks)[0]].append(i)
    R=[]
    for t,J in sorted(G.items()):
        z=tag(K[J[0]],d,marks)[1];assert len(J)==z,(t,len(J),z);R.append((J[0],z,t))
    a,b=(j+1)%3,(j+2)%3;N=len(R);H=N+320;A0=np.zeros((H,N),dtype=np.int64)
    @memo(None)
    def co(u):
        p,q=divmod(u,n);a,b=divmod(p,d);c,g=divmod(q,d)
        return a,c,name(b,d),name(g,d)
    @memo(330000)
    def row(u,v):
        a,b,i,j=co(u);c,e,k,t=co(v);V,b0=collapse((i,j,k,t),marks);q=prod(d-3-marks-p for p in range(b0));assert q
        x=sum((2*v+o+4)*(128**i) for i,(o,v) in enumerate(zip((a,b,c,e),V)))
        return x,q
    @memo(None)
    def mix(h):
        g=(h+0x9E3779B97F4A7C15)&MASK;g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%H,((g>>21)%(P-1))+1, ((g>>10)^g)%H,((g>>33)%(P-1))+1
    @memo(1000)
    def col(k):
        i,n0,T=R[k];Z=defaultdict(int)
        for u,w in A[i][a]:
            for v,z in A[i][b]:Z[row(u,v)]+=w*z
        return {r:q0 for (r,den),c in Z.items() if (q0:=c*n0*pow(den,-1,P)%P)}
    for k in range(N):
        for h,x in col(k).items():
            i,u,j0,v=mix(h);A0[i,k]=(int(A0[i,k])+u*x)%P;A0[j0,k]=(int(A0[j0,k])+v*x)%P
    Z=nmod_mat(A0.tolist(),P);h=Z.rank();D=[]
    if h<N:
        V,k0=Z.nullspace();assert k0==N-h
        for l in range(k0):
            w={i:int(V[i,l]) for i in range(N) if int(V[i,l])};W=defaultdict(int)
            for i,c in w.items():
                for r,z in col(i).items():W[r]=(W[r]+c*z)%P
            if not any(W.values()):D.append([(R[i][2],c) for i,c in w.items()])
    v=dict(d=d,marks=marks,mode=j,columns=N,rank_lower=h,verified_relations=D,elapsed=perf_counter()-start)
    print({k:x for k,x in v.items() if not isinstance(x,list)},'relation support',[len(x) for x in D],flush=True);return v

def run(d,mode,marks):
    Q=prepare(d,mode);R=[]
    for m in marks:
        for j in range(3):
            r=rank(d,m,j,Q);R.append(r)
            (HERE/f'E34-LITA-zero-diagonal-kernels-d{d}-mask{"".join(map(str,mode))}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])),list(map(int,sys.argv[3].split(','))) if len(sys.argv)>3 else [0,1,2,3])
