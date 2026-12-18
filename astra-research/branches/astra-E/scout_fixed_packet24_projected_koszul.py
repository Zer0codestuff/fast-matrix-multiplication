"""Larger exact exterior flattenings on the 24-term fixed collision component."""
from itertools import permutations
from math import comb
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json
import numpy as np
from flint import nmod_mat
from merge_weighted_pairs_exact import load,read
from koszul_collision_packet_bounds import koszul,local_tensor,P
HERE=Path(__file__).resolve().parent

def run():
    prefix='49x54x53_m60246_Q_global_marked_drop'
    Q=json.load(open(HERE/(prefix+'-koszul-packet-rank-obstructions.json')))
    c,=[q for q in Q if len(q['ids'])==24];I=set(c['ids'])
    with gzip.open(HERE/(prefix+'.txt.gz'),'rt') as s:
        load(s);G={i:read(L) for i,L in enumerate(s) if i in I}
    T=local_tensor([G[i] for i in c['ids']]);rng=Random(8823);data=[];opts=[]
    for a,b,c0 in permutations(range(3)):
        M=T.transpose(a,b,c0);n,u,v=M.shape
        for r in range(4,n+1):
            for p in range(1,r-1):
                e,f,d=comb(r,p+1)*v,comb(r,p)*u,comb(r-1,p)
                if e*f>10000000 or (min(e,f)+d-1)//d<21 or (r,p)>(r,r-1-p):continue
                opts.append((e*f,(a,b,c0),r,p))
    best=20;start=perf_counter();dest=HERE/'d27-fixed-packet24-projected-koszul.json'
    for _,axes,r,p in sorted(opts):
        if best>=24:break
        U=T.transpose(axes);n,u,v=U.shape
        for k in range(2 if r<n else 1):
            W=np.array([[rng.randrange(13) for _ in range(n)] for _ in range(r)],dtype=np.int64) if r<n else np.eye(n,dtype=np.int64)
            V=(W@U.reshape(n,-1)%P).reshape(r,u,v);D=comb(r-1,p);A=koszul(V,p)
            if (min(A.shape)+D-1)//D<=best:continue
            R=nmod_mat(A.tolist(),P).rank();best=max(best,(R+D-1)//D)
            print(axes,r,p,A.shape,R,D,(R+D-1)//D,'best',best,'time',round(perf_counter()-start,2),flush=True)
            data.append(dict(axes=axes,r=r,p=p,projection=W.tolist(),shape=A.shape,rank=R,rank_one_bound=D,lower=(R+D-1)//D))
            dest.write_text(json.dumps(dict(packet=c['ids'],target=len(G),data=data,best=best),indent=2))
    print('best',best,'time',round(perf_counter()-start,2),flush=True)

if __name__=='__main__':run()
