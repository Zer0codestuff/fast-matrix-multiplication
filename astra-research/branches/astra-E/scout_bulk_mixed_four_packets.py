"""Small additions to the certified minimal tetrahedral bulk packet."""
from collections import defaultdict
from itertools import permutations
from math import comb
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json
import numpy as np
from flint import nmod_mat
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from koszul_collision_packet_bounds import koszul,local_tensor,P
HERE=Path(__file__).resolve().parent

def run():
    T=trace_post_e20(27);C=set(range(5,9));Z=set();G=defaultdict(list)
    for i,(tag0,tag) in enumerate(T):
        typ,V,S=tag0;S=S[0]
        if typ.startswith('triangle') and set(V)<=C:Z.add(i)
        if typ=='edge' and V in ((5,6),(6,5)):
            G[f'edge {V}'].append(i);G[f'edge {V} block {S//3}'].append(i)
        if typ.startswith('triangle') and set(V)-C=={0} and set(V)&C=={5,6}:
            G['anchor 0 pair {5,6}'].append(i)
        if typ=='boundary' and V==(5,):
            G[f'boundary {V} block {S//3}'].append(i)
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';ID=Z|{i for A in G.values() for i in A}
    with gzip.open(p,'rt') as s:
        load(s);E={j:read(L) for j,L in enumerate(s) if j in ID}
    source=[E[j] for j in sorted(Z)];rng=Random(656278);out=[];start=perf_counter()
    for key,B in sorted(G.items(),key=lambda x:len(x[1])):
        V=local_tensor(source+[E[j] for j in B]);n=len(Z)+len(B);best=max(V.shape);data=[]
        for d in (2,3):
            if best==n:break
            r=2*d+1;D=comb(r-1,d)
            choices=[]
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                sh=V.shape;choices.append((min(sh[b],sh[c]),a,b,c))
            for _,a,b,c in sorted(choices,reverse=True)[:2]:
                U=V.transpose(a,b,c);x,y,z=U.shape
                if (comb(r,d)*min(y,z)+D-1)//D<=best:continue
                W=np.array([[rng.randrange(11) for _ in range(x)] for k in range(r)],dtype=np.int64)
                F=(W@U.reshape(x,-1)%P).reshape(r,y,z)
                A=koszul(F,d);R=nmod_mat(A.tolist(),P).rank();best=max(best,(R+D-1)//D)
                data.append(dict(axes=(a,b,c),p=d,projection=W.tolist(),row_dim=A.shape[0],col_dim=A.shape[1],rank=R))
                if best==n:break
        row=dict(label=key,additional=B,terms=n,shape=V.shape,lower=best,checks=data);out.append(row)
        print(key,n,V.shape,'exact lower',best,'sec',round(perf_counter()-start,1),flush=True)
        (HERE/'d27-bulk-mixed-four-lower-bounds.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':run()
