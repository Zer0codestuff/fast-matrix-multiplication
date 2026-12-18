"""Small local block reductions for pure two-ordinary-vertex edge packets."""
from itertools import combinations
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
from obstruction_collision_packet_ranks import witness
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def run():
    T=trace_post_e20(27);C={5,6};g={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:load(s);W={j:read(L) for j,L in enumerate(s) if j in g}
    F={r:dict((t[2][0],j) for j,t in g.items() if t[1]==r) for r in ((5,6),(6,5))};res=[]
    for e,J in F.items():
        for m in ((0,1),(2,3),(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,2,3)):
            ids=[J[i] for i in range(12) if i//3 in m];V=[W[j] for j in ids];X=witness(V);T0=local_tensor(V);A=[]
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                H=T0.transpose(a,b,c);r=H.shape[0]
                for k in range(1,r-1):
                    D=comb(r-1,k)
                    if comb(r,k+1)*H.shape[2]*comb(r,k)*H.shape[1]>10000000 or X['lower']>=len(ids):continue
                    Z=koszul(H,k);R=nmod_mat(Z.tolist(),P).rank();s=(R+D-1)//D
                    X['lower']=max(s,X['lower']);A.append((a,k,Z.shape,R,D))
            X|=dict(edge=e,blocks=m,ids=ids,checks=A);res.append(X);print(e,m,len(ids),X['span_dims'],X['lower'],flush=True)
    (HERE/'d27-bulk-edge-pair-ranks.json').write_text(json.dumps(res,indent=2))
if __name__=='__main__':run()
