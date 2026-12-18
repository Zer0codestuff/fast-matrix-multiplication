"""Generic rather than elementary slice pairs for exact edge commutator bounds."""
from itertools import product,combinations
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json
import numpy as np
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from koszul_collision_packet_bounds import local_tensor,P,rank
from obstruction_collision_packet_ranks import inv
HERE=Path(__file__).resolve().parent

def run():
    T=trace_post_e20(27);C={5,6};g={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:load(s);W={j:read(L) for j,L in enumerate(s) if j in g}
    F={r:dict((t[2][0],j) for j,t in g.items() if t[1]==r) for r in ((5,6),(6,5))}
    keys=[('r' if v[0]==6 else 'f')+str(s) for v,s in product(F,range(4))]
    G={q:[F[(5,6) if q[0]=='f' else (6,5)][3*int(q[1])+i] for i in range(3)] for q in keys}
    A=[('f1','f3','r1','r3'),tuple(keys),tuple(keys[:4]),tuple(keys[4:])]
    A.extend(t for s in range(2,5) for t in combinations(keys,s) if t not in A)
    rng=Random(9678);data=[];start=perf_counter()
    for m in A:
        V=[W[i] for k in m for i in G[k]];T=local_tensor(V);out=[];best=max(T.shape)
        for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
            U=T.transpose(a,b,c);x,y,z=U.shape;t=min(y,z);U=U[:,:t,:t]
            for j in range(40):
                W0=np.array([[rng.randrange(11) for _ in range(x)] for k in range(3)],dtype=np.int64)
                H=(W0@U.reshape(x,-1)%P).reshape(3,t,t);Q=inv(H[0])
                if Q is None:continue
                X,Y=H[1]@Q%P,H[2]@Q%P;R=rank((X@Y-Y@X)%P);v=t+(R+1)//2
                if v<=best:continue
                best=v;out.append(dict(axes=(a,b,c),slices=W0.tolist(),comm_rank=R,square=t,lower=best))
                if best==len(V):break
            if best==len(V):break
        row=dict(blocks=m,terms=len(V),shape=T.shape,lower=best,witnesses=out);data.append(row)
        print(m,len(V),T.shape,best,'time',round(perf_counter()-start,1),flush=True)
        (HERE/'d27-bulk-edge-generic-commutators.json').write_text(json.dumps(data,indent=2))
if __name__=='__main__':run()
