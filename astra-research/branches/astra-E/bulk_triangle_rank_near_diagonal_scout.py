"""Check square-slice commutator bound for one bulk 16-product triangle packet."""
from pathlib import Path
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from obstruction_collision_packet_ranks import witness
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
 p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';R=trace_post_e20(27);S={i for i,(r,t) in enumerate(R) if set(r[1])=={5,6,7}};assert len(S)==16
 q=[]
 with gzip.open(p,'rt') as s:
    load(s)
    for i,L in enumerate(s):
        if i in S:q.append(read(L))
 res=witness(q);res['terms']=sorted(S);print(json.dumps(res,indent=2));(HERE/'d27-bulk-triangle-strassen-bound.json').write_text(json.dumps(res,indent=2))
