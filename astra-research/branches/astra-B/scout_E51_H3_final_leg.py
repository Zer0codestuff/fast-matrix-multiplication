from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'astra-E'))
"""Marked orbital pair kernels of the improved odd oblique defect completions."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import prod
import gzip,sys,json
import numpy as np
from flint import nmod_mat
from merge_weighted_pairs_exact import load,read
from five_cut_transport import HERE
from pathlib import Path
HERE=Path(__file__).resolve().parent
from scout_LITA_diagonal_pair_kernels import MASK


def run(n,pth,p,marks,cut):
    start=perf_counter();d=n//2;fixed=tuple(sorted(set((0,1,2,3,d-1,d,*cut))));o=len(fixed);deleted=set(d+i for i in cut)
    ord0=[v for v in range(d) if v not in fixed];labels={h:i for i,h in enumerate((*fixed,*ord0))}
    tags=json.load(open(str(pth).removesuffix('.txt.gz')+'-tags.json'));K=[];A=[]
    with gzip.open(pth,'rt') as f:
        shape,r=load(f)
        for g,l in zip(tags,f,strict=True):
            _,V=read(l);K.append((g[0],tuple(labels[x] for x in g[1]),g[2]));A.append([tuple((i,c%p) for i,c in W if c%p) for W in V])
    assert len(K)==r;O=[]
    for t in marks:
        s=o+t;m=len(ord0)-t;H=defaultdict(list)
        def canon(seq):
            V={};return tuple(i if i<s else V.setdefault(i,s+len(V)) for i in seq),len(V)
        def tag(g):
            k,V,r=g;A0=[canon(V[i:]+V[:i]) for i in range(3)] if k=='cube' else [canon(V)];U,b=min(A0);s0=sum(k==U for k,b in A0);q=prod(m-i for i in range(b));assert q%s0==0;return (k,U,r),q//s0
        for i,k in enumerate(K):H[tag(k)[0]].append(i)
        T=[]
        for h,J in sorted(H.items()):
            f,x=tag(K[J[0]]);assert x==len(J),(h,x,len(J));T.append((J[0],x,f))
        nn=len(T);rows=nn+320
        @memo(None)
        def co(j,u):
            r,s=divmod(u,shape[(j+1)%3]);R=list(range(shape[j])) if shape[j]!=2*d-len(cut) else [i for i in range(2*d) if i not in deleted]; U=list(range(shape[(j+1)%3])) if shape[(j+1)%3]!=2*d-len(cut) else [i for i in range(2*d) if i not in deleted];r=R[r];s=U[s];a,b=divmod(r,d);c,e=divmod(s,d);return (a if a<2 else 0),(c if c<2 else 0),(labels[b] if a<2 else labels[d]),(labels[e] if c<2 else labels[d])
        for j in (tuple(map(int,sys.argv[6].split(','))) if len(sys.argv)>6 else (2,)):
            A0=np.zeros((rows,nn),dtype=np.int64);a,b=(j+1)%3,(j+2)%3;ts=perf_counter()
            @memo(330000)
            def row(u,v):
                j,k,i,l=co(a,u);s,t,c,e=co(b,v);Q,d0=canon((i,l,c,e));R=prod(m-q for q in range(d0));assert R
                z=sum((2*y+w)*(128**i) for i,(w,y) in enumerate(zip((j,k,s,t),Q)));return z,R
            @memo(None)
            def mix(h):
                g=(h+0x9E3779B97F4A7C15)&MASK;g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
                return g%rows,((g>>21)%(p-1))+1, ((g>>10)^g)%rows,((g>>33)%(p-1))+1
            @memo(600)
            def col(k):
                i,n0,T0=T[k];Z=defaultdict(int)
                for u,w in A[i][a]:
                    for v,z in A[i][b]:Z[row(u,v)]+=w*z
                return {u:q for (u,s),v in Z.items() if (q:=v*n0*pow(s,-1,p)%p)}
            for k in range(nn):
                for g,z in col(k).items():
                    i,u,l,v=mix(g);A0[i,k]=(int(A0[i,k])+u*z)%p;A0[l,k]=(int(A0[l,k])+v*z)%p
            M=nmod_mat(A0.tolist(),p);h=M.rank();out=[]
            if h<nn:
                R,s0=M.nullspace();assert s0==nn-h
                for l in range(s0):
                    w={i:int(R[i,l]) for i in range(nn) if int(R[i,l])};Z=defaultdict(int)
                    for i,c in w.items():
                        for k,v in col(i).items():Z[k]=(Z[k]+c*v)%p
                    if not any(Z.values()):out.append([(T[i][2],v) for i,v in w.items()])
            obj=dict(shape=shape,n=n,marks=t,removed_leg=j,prime=p,rank_lower=h,columns=nn,relations=out,secs=perf_counter()-ts,rows=row.cache_info().currsize)
            print({k:v for k,v in obj.items() if k!='relations'},'kernel support',list(map(len,out)),flush=True);O.append(obj)
            (HERE/f'B-E51-final-leg-pair-kernels-{pth.name.removesuffix(".txt.gz")}-p{p}.json').write_text(json.dumps(O,indent=2)+'\n')
    print('elapsed',round(perf_counter()-start,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),list(map(int,sys.argv[4].split(','))),tuple(map(int,sys.argv[5].split(','))))
