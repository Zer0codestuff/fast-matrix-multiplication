"""Look for cubic-order savings in isolated all-ordinary triangle packets."""
from collections import Counter
from itertools import permutations
from pathlib import Path
from time import perf_counter
from math import comb
import gzip,json,sys
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from scout_collision_packets import rank
from koszul_collision_packet_bounds import local_tensor,koszul,rank as matrix_rank
HERE=Path(__file__).resolve().parent


def run(d=27,maxk=7):
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';R=trace_post_e20(d);B={k:[] for k in range(3,maxk+1)}
    with gzip.open(p,'rt') as s:
        shape,n=load(s);assert n==len(R)
        for i,L in enumerate(s):
            raw,T=R[i];V=raw[1]
            if len(V)!=3 or any(v<5 or v>=d-1 for v in V):continue
            j=max(V)-4
            if j>maxk:continue
            z=read(L)
            for k in range(j,maxk+1):B[k].append(z)
    results=[]
    for k,H in B.items():
        start=perf_counter();ranks=[rank([v[j] for _,v in H]) for j in range(3)]
        line=dict(vertices=k,terms=len(H),factor_ranks_mod=ranks,rank_lower=max(ranks));assert len(H)==16*comb(k,3)
        if k==3 and max(ranks)<len(H):
            T=local_tensor(H);best=max(ranks);data=[]
            for a,b,c in permutations(range(3)):
                Z=T.transpose(a,b,c);r,q,s=Z.shape
                for p0 in (1,2):
                    if p0>=r-1:continue
                    rows=comb(r,p0+1)*s;cols=comb(r,p0)*q
                    if max(rows,cols)>5000:continue
                    W=koszul(Z,p0);rr=matrix_rank(W);D=comb(r-1,p0);bound=(rr+D-1)//D;best=max(best,bound)
                    data.append(dict(order=[a,b,c],p=p0,rank=rr,rank_one_bound=D,dim=W.shape))
                    if best>=len(H):break
                if best>=len(H):break
            line['koszul']=data;line['rank_lower']=best
        line['seconds']=round(perf_counter()-start,3);print(json.dumps(line),flush=True);results.append(line)
    (HERE/'d27-bulk-triangle-packets.json').write_text(json.dumps(results,indent=2))

if __name__=='__main__':run(27,int(sys.argv[1]) if len(sys.argv)>1 else 7)
