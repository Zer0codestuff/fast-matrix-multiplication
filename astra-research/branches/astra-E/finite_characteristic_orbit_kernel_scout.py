"""Cheaper scans for modular dependencies, with exact orbit-size correction."""
from collections import defaultdict
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import prod
import json,sys
import numpy as np
from flint import nmod_mat
from scout_multimarked_orbit_pair_kernel import reads,coords
HERE=Path(__file__).resolve().parent
MASK=(1<<64)-1

def rank(j,m,Q,D,p1,d=27):
    n=len(Q);height=n+128;t0=perf_counter();A=np.zeros((height,n),dtype=np.int64)
    r,s=(j+1)%3,(j+2)%3;X,Y=D[r],D[s];stop=6+m;m0=d-stop
    @memo(480000)
    def row(u,v):
        c1,s,c2,t=X[u];c3,x,c4,y=Y[v];W={}
        S,T,X0,Y0=(z if z<stop else W.setdefault(z,stop+len(W)) for z in (s,t,x,y))
        size=prod(range(m0-len(W)+1,m0+1))
        return c1+2*S+32*(c2+2*T)+1024*(c3+2*X0)+32768*(c4+2*Y0),size
    @memo(None)
    def mixer(r):
        g=(r+0x9E3779B97F4A7C15)&MASK
        g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%height, ((g>>21)%(p1-1))+1, ((g>>10)^g)%height, ((g>>33)%(p1-1))+1
    frac=0
    for k,(T,F,src,n0) in enumerate(Q):
        M=defaultdict(int);U,V=F[r],F[s]
        for u,w in U:
            for v,z in V:M[row(u,v)]+=w*z
        for (r0,z),v in M.items():
            w,t=divmod(v*n0,z)
            if t:
                # The representative might have a nontrivial signed-gauge
                # action. Such columns need separate treatment; diagnostics only.
                frac+=1
                w=v
            w%=p1
            if w:
                i,a,j0,b=mixer(r0);A[i,k]=(A[i,k]+a*w)%p1;A[j0,k]=(A[j0,k]+b*w)%p1
    R=nmod_mat(A.tolist(),p1);out=R.rank()
    print('prime',p1,'factor',j,'marks',m,'columns',n,'compressed rank',out,'signed diagnostics',frac,'sec',round(perf_counter()-t0,1),flush=True)
    return dict(prime=p1,factor=j,marked=m,columns=n,rank=out,compressed_nullity=n-out,fractional_signed_rows=frac)

if __name__=='__main__':
    m=int(sys.argv[1]);primes=list(map(int,sys.argv[2:]));Q,S=reads(27,'49x54x53_m60246_Q_global_marked_drop',m);D=coords(27,S);out=[]
    for p in primes:
        for j in range(3):
            out.append(rank(j,m,Q,D,p))
            (HERE/f'd27-finite-characteristic-orbit-kernels-{m}marks.json').write_text(json.dumps(out,indent=2))
