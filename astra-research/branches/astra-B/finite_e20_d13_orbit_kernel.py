"""Small-prime exact marked orbit scan of the E20 pair maps; branch-local outputs."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import product
from math import prod
from fractions import Fraction as F
from pathlib import Path
import json,sys,time,hashlib
import numpy as np
from flint import nmod_mat
from e12_circuit import circuit,Tape,N
from evaluate_mod_fmm import clone
from modular_common_factor import SparseRows

MASK=(1<<64)-1

def rename(seq,d,m,wreath=0):
    stop=6+m;m0=d-stop
    if not wreath:
        seen={};v=tuple(i if i<stop else seen.setdefault(i,stop+len(seen)) for i in seq)
        return v,prod(m0-j for j in range(len(seen)))
    sizes=(m0//wreath,wreath) if isinstance(wreath,int) else tuple(wreath)
    assert prod(sizes)==m0
    M={};out=[]
    for i in seq:
        if i<stop:out.append(i);continue
        h=i-stop;digit=[]
        for a in reversed(sizes):digit.append(h%a);h//=a
        assert h==0;digit=list(reversed(digit));k=0
        for depth,x in enumerate(digit):
            seen=M.setdefault(tuple(digit[:depth]),{})
            z=seen.setdefault(x,len(seen));k=k*sizes[depth]+z
        out.append(stop+k)
    n=prod(sizes[len(a)]-j for a,W in M.items() for j in range(len(W)))
    return tuple(out),n


def marked(T,d,m,wreath=0):
    k,V,b=T
    V=tuple(v if v<5 else 5 if v==d-1 else -1 if v==d else v+1 for v in V)
    Q=[rename(V[i:]+V[:i],d,m,wreath) for i in range(3)] if k=='triangle_cube' else [rename(V,d,m,wreath)]
    w,n=min(Q);s=sum(i==w for i,k in Q)
    assert n%s==0
    return (k,w,b),n//s


def axes(d):
    order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
    S0={(1,2),(0,2),(1,3),(0,3),(1,0)};S2={(0,2)}
    return [[x for x in order if p==1 or x not in (S0 if p==0 else S2)] for p in range(3)]

def prepare(d,p,m,wreath=0):
    A,T,out,W,sy,fr,tags=circuit(d,variant='e20',meta=True);G=defaultdict(list)
    for i,k in enumerate(tags):G[marked(k,d,m,wreath)[0]].append(i)
    I=sorted(G);R=[(G[k][0],len(G[k]),k) for k in I]
    U,V=zip(*(clone(t,o,p) for t,o in zip(T,out,strict=True)),strict=True)
    F0=[SparseRows(t,p) for t in U];axes0=axes(d);assert list(map(len,axes0))==A
    coords=[list(product(axes0[l],axes0[(l+1)%3])) for l in range(3)]
    assert all(marked(tags[i],d,m,wreath)[1]==n for i,n,k in R)
    return A,T,out,W,U,V,R,G,F0,coords

def scout(d,p,m,j,Q,wreath=0):
    shape,T,out,W,U,V,R,G,F0,coords=Q
    t=time.monotonic();n=len(R);height=n+320;A=np.zeros((height,n),dtype=np.int8 if p<128 else np.int64)
    r,s=(j+1)%3,(j+2)%3;X,Y=coords[r],coords[s];stop=6+m;m0=d-stop
    @lru_cache(360000)
    def row(u,v):
        C0,C1=X[u];C2,C3=Y[v];L=(C0,C1,C2,C3)
        seq,sz=rename(tuple(a for c,a in L),d,m,wreath);assert sz>0
        key=sum((2*a+c)*256**i for i,(a,(c,_)) in enumerate(zip(seq,L,strict=True)));return key,sz
    @lru_cache(None)
    def mix(k):
        g=(k+0x9E3779B97F4A7C15)&MASK
        g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%height, ((g>>21)%(p-1))+1, ((g>>10)^g)%height, ((g>>33)%(p-1))+1
    @lru_cache(128 if n>3200 else 2048)
    def col(k0):
        i,n0,T=R[k0];D=defaultdict(int)
        for u,w in F0[r].row(V[r][i]).items():
            for v,z in F0[s].row(V[s][i]).items():D[row(u,v)]+=w*z
        L={}
        for (c,sz),z in D.items():
            w,tail=divmod(z*n0,sz);assert tail==0,(j,m,k0,T,c,sz,z,n0)
            if w%p:L[c]=w%p
        return L
    for k in range(n):
        for h,a in col(k).items():
            i,x,j0,y=mix(h);A[i,k]=(int(A[i,k])+x*a)%p;A[j0,k]=(int(A[j0,k])+y*a)%p
        if k%500==0:print('columns',j,k,n,'secs',round(time.monotonic()-t,1),flush=True)
    B=nmod_mat(A.tolist(),p);h=B.rank();result=dict(d=d,p=p,marks=m,wreath_block_size=wreath,mode=j,columns=n,sketched_rank=h,sketch_sha256=hashlib.sha256(A.tobytes()).hexdigest())
    if h<n:
        X,n0=B.nullspace();assert n-n0==h
        found=[]
        # This residual uses the full coefficient quotient, not the sketch.
        for k in range(n0):
            w={i:int(X[i,k]) for i in range(n) if int(X[i,k])}
            H=defaultdict(int)
            for i,a in w.items():
                for j0,b in col(i).items():H[j0]=(H[j0]+a*b)%p
            err=sum(v!=0 for v in H.values())
            if not err:
                u=[(R[i][2],v) for i,v in w.items()];found.append(u)
                print('exact full-row dependency',d,p,m,j,'orbit support',len(w),flush=True)
        result['verified_relations']=found;result['tested_nulls']=n0
    result.update(seconds=time.monotonic()-t,rows_cached=row.cache_info().currsize,full_column_exact_quotients=True)
    print(result if not result.get('verified_relations') else {**result,'verified_relations':len(result['verified_relations'])},flush=True)
    return result

def run(d=13,p=5,m=0,wreath=0,mode=-1):
    if wreath:
        shapes=tuple(map(int,wreath.split(','))) if isinstance(wreath,str) and ',' in wreath else ((d-6-m)//int(wreath),int(wreath))
        assert prod(shapes)==d-6-m and max(shapes)<p;wreath=shapes
    Q=prepare(d,p,m,wreath);A=[]
    for j in ([mode] if mode>=0 else [0,2] if mode==-2 else range(3)):
        q=scout(d,p,m,j,Q,wreath);A.append(q)
        tail=('-w'+'-'.join(map(str,wreath))+(f'-j{mode}' if mode>=0 else f'-skip1' if mode==-2 else '')) if wreath else ''
        Path(f'E20-FIELD-ORBIT-d{d}-p{p}-m{m}'+tail+'.json').write_text(json.dumps(A,indent=2)+'\n')
        if q.get('verified_relations'):break
if __name__=='__main__':
    A=sys.argv[1:];run(int(A[0]) if A else 13,int(A[1]) if len(A)>1 else 5,int(A[2]) if len(A)>2 else 0,A[3] if len(A)>3 and A[3]!='0' else 0,int(A[4]) if len(A)>4 else -1)
