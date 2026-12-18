"""Certify rank lower bounds by exact deterministic modular row compression."""
from functools import lru_cache as memo
from collections import defaultdict
from pathlib import Path
from time import perf_counter
import json,sys
import numpy as np
from flint import nmod_mat
from scout_multimarked_orbit_pair_kernel import reads,coords
HERE=Path(__file__).resolve().parent
P=10000019
MASK=(1<<64)-1


def rank(f,nmark,Q,D):
    n=len(Q);height=n+48;t0=perf_counter();A=np.zeros((height,n),dtype=np.int64)
    a,b=(f+1)%3,(f+2)%3;X,Y=D[a],D[b];stop=6+nmark
    @memo(480000)
    def c(u,v):
        c1,s,c2,t=X[u];c3,x,c4,y=Y[v];W={}
        S,T,X0,Y0=(z if z<stop else W.setdefault(z,stop+len(W)) for z in (s,t,x,y))
        return c1+2*S+32*(c2+2*T)+1024*(c3+2*X0)+32768*(c4+2*Y0)
    @memo(None)
    def mixer(r):
        g=(r+0x9E3779B97F4A7C15)&MASK
        g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%height, ((g>>21)%(P-1))+1, ((g>>10)^g)%height, ((g>>33)%(P-1))+1
    for k,(T,F,src,n0) in enumerate(Q):
        M=defaultdict(int);U,V=F[a],F[b]
        for u,w in U:
            for v,z in V:M[c(u,v)]+=w*z
        for r,v in M.items():
            v%=P
            if v:
                i,w,j,z=mixer(r);A[i,k]=(A[i,k]+w*v)%P;A[j,k]=(A[j,k]+z*v)%P
    print('compressed matrix',f,nmark,A.shape,'secs',round(perf_counter()-t0,2),flush=True)
    R=nmod_mat(A.tolist(),P);out=R.rank();print('rank',f,nmark,out,'nullity at most',n-out,'secs',round(perf_counter()-t0,2),flush=True)
    return dict(factor=f,marked=nmark,columns=n,rank_lower_bound=out,nullity_upper_bound=n-out,prime=P,compressed_rows=height)

if __name__=='__main__':
 nmark=int(sys.argv[1]) if len(sys.argv)>1 else 3
 factors=list(map(int,sys.argv[2])) if len(sys.argv)>2 else [1]
 name=sys.argv[3] if len(sys.argv)>3 else '49x54x53_m60290_Q_pairmerged';Q,S=reads(27,name,nmark);D=coords(27,S);out=[]
 p=HERE/f'compressed-marked{nmark}-kernel-d27-f{"".join(map(str,factors))}{"-E20" if "60246" in name else ""}.json'
 for f in factors:
    out.append(rank(f,nmark,Q,D));p.write_text(json.dumps(out,indent=2))
