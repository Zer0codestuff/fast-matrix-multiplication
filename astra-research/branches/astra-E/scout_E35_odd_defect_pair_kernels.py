"""Find new exact marked orbit pair dependencies after the odd-LITA defect crop."""
from collections import defaultdict,Counter
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from time import perf_counter
from math import prod
import sys,json,hashlib
import numpy as np
from flint import nmod_mat
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from scout_LITA_diagonal_pair_kernels import collapse,name,MASK


def tag(T,d,k):
    t,V,b=T;V=tuple(name(x,d) for x in V);Q=[collapse(V[i:]+V[:i],k) for i in range(3)] if t=='cube' else [collapse(V,k)];w,m=min(Q);s=sum(i==w for i,k in Q)
    z=prod(d-3-k-i for i in range(m));assert z%s==0
    return (t,w,b),z//s


def prepare(d,mask,p):
    n=2*d+1;t=d-2;X=n-1;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(n);views=(U._View(ctx),)*3;P,Q=construct.odd_basis(n)
    L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];A=[];T=[];dead=Counter();s0=perf_counter()
    for X0,tags in trace(U,d):
        for g,E in zip(tags,X0(ctx,views),strict=True):
            if not all(E):continue
            R=[]
            for k,V in enumerate(E):
                j=(k+1)%3;cut_i=k in mask;cut_j=j in mask;W=defaultdict(int)
                for i,w in V.items():
                    a,b=divmod(i,n)
                    for (u,p0),(v,q0) in product(L[a],K[b]):
                        if cut_i and u==X or cut_j and v==X:continue
                        W[u*n+v]+=w*p0*q0
                W={i:c for i,z in W.items() if (c:=z%p)}
                if not W:dead[g[0],k]+=1;break
                R.append(list(W.items()))
            if len(R)!=3:continue
            A.append(R);T.append(g)
    print('d',d,'parameters',mask,'terms',len(A),'vanish',dict(dead),'sec',round(perf_counter()-s0,1),flush=True);return A,T


def rank(d,marks,j,Q,p,raw=False):
    n=2*d+1;start=perf_counter();A,K=Q;G=defaultdict(list)
    for i,T in enumerate(K):G[tag(T,d,marks)[0]].append(i)
    R=[]
    for t,J in sorted(G.items()):
        z=tag(K[J[0]],d,marks)[1];assert len(J)==z,(t,len(J),z);R.append((J[0],z,t))
    a,b=(j+1)%3,(j+2)%3;N=len(R);H=N+320;A0=np.zeros((H,N),dtype=np.int64)
    @memo(None)
    def co(u):
        p,q=divmod(u,n)
        if raw:
            a,b=divmod(p,d+1);c,g=divmod(q,d+1);return a,c,name(b,d),name(g,d)
        a,b=divmod(p,d);c,g=divmod(q,d)
        return (a if a<2 else 0),(c if c<2 else 0),(name(b,d) if a<2 else -1),(name(g,d) if c<2 else -1)
    @memo(330000)
    def row(u,v):
        a,b,i,j=co(u);c,e,k,t=co(v);V,b0=collapse((i,j,k,t),marks);q=prod(d-3-marks-p for p in range(b0));assert q
        x=sum((2*v+o+4)*(128**i) for i,(o,v) in enumerate(zip((a,b,c,e),V)))
        return x,q
    @memo(None)
    def mix(h):
        g=(h+0x9E3779B97F4A7C15)&MASK;g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%H,((g>>21)%(p-1))+1, ((g>>10)^g)%H,((g>>33)%(p-1))+1
    @memo(1000)
    def col(k):
        i,n0,T=R[k];Z=defaultdict(int)
        for u,w in A[i][a]:
            for v,z in A[i][b]:Z[row(u,v)]+=w*z
        return {r:q0 for (r,den),c in Z.items() if (q0:=c*n0*pow(den,-1,p)%p)}
    for k in range(N):
        for h,x in col(k).items():
            i,u,j0,v=mix(h);A0[i,k]=(int(A0[i,k])+u*x)%p;A0[j0,k]=(int(A0[j0,k])+v*x)%p
    Z=nmod_mat(A0.tolist(),p);h=Z.rank();D=[]
    if h<N:
        V,k0=Z.nullspace();assert k0==N-h
        for l in range(k0):
            w={i:int(V[i,l]) for i in range(N) if int(V[i,l])};W=defaultdict(int)
            for i,c in w.items():
                for r,z in col(i).items():W[r]=(W[r]+c*z)%p
            if not any(W.values()):D.append([(R[i][2],c) for i,c in w.items()])
    v=dict(d=d,marks=marks,mode=j,columns=N,rank_lower=h,verified_relations=D,elapsed=perf_counter()-start)
    print({k:x for k,x in v.items() if not isinstance(x,list)},'relation support',[len(x) for x in D],flush=True);return v


def run(d,mode,marks,p):
    Q=prepare(d,mode,p);R=[]
    for m in marks:
        for j in range(3):
            r=rank(d,m,j,Q,p);R.append(r)
            (HERE/f'E35-odd-defect-pair-kernels-d{d}-mask{"".join(map(str,mode))}-p{p}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])),list(map(int,sys.argv[3].split(','))) if len(sys.argv)>3 else [0,1,2,3],int(sys.argv[4]) if len(sys.argv)>4 else 65521)
