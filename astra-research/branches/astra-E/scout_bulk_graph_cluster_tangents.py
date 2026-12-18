"""Cross-pair tangent search on 3 ordinary names, with optional pure triangle."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from scout_edge_plus_anchored_triangles import tangent
HERE=Path(__file__).resolve().parent

def run():
    T=trace_post_e20(27);C=set(range(5,5+k0));pair={}
    for E in combinations(sorted(C),2):
        pair[E]=[i for i,(r,s) in enumerate(T) if r[0]=='edge' and set(r[1])==set(E)]
        assert len(pair[E])==24
    tri=[i for i,(r,s) in enumerate(T) if r[0].startswith('triangle') and set(r[1])<=C];assert len(tri)==16*__import__('math').comb(k0,3)
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';ID=set(tri)|{i for J in pair.values() for i in J}
    with gzip.open(p,'rt') as s:load(s);G={j:read(L) for j,L in enumerate(s) if j in ID}
    out=[];t0=perf_counter()
    for I in (list(i for J in pair.values() for i in J),list(i for J in pair.values() for i in J)+tri):
        B=[G[i] for i in I];Z,_=tangent(B,scaled=True)
        print('cluster',len(I),'grams',Z['shape'],'nullity',Z['nullity_upper'],'elementary',Z['elementary_span'],'extra',Z['excess'],
              'modular proposal support lengths',[len(v) for v in Z['unlifted_proposals']][:20],'sec',round(perf_counter()-t0,1),flush=True)
        out.append(dict(ids=I,terms=len(I),tangent_data=Z))
        (HERE/f'd27-E20-bulk-{k0}-edge-triangle-cluster-tangents.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':k0=int(__import__('sys').argv[1]);run()
