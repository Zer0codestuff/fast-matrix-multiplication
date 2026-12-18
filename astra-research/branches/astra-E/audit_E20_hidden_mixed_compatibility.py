"""Cross-grade second-order compatibility of the edge hidden line and mixed family."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from rankone_slice_locus_packets import kernel
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=set(s['ids']);L=trace_post_e20(27);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f)
        for i,L0 in enumerate(f):
            if i in I:G[i]=read(L0)
    A={i:[dict(v) for v in U] for i,(w,U) in G.items()};r0={i:q[0] for i,q in G.items()}
    edge={((t[1]),t[2][0]):i for i in I for t,_ in (L[i],) if t[0]=='edge'}
    H={}
    for (V,k),i in edge.items():
        rr,kk=divmod(k,3)
        if rr not in (1,3):continue
        j=(-kk)%3;s0=edge[(tuple(reversed(V)),3+(1-j)%3)]
        H[i]=(j,{k:F(x if rr==1 else -x) for k,x in A[s0][j].items()})
    D=[{i:(j,{k:F(x) for k,x in U}) for i,j,U in E} for E in s['directions']]
    cols=[]
    for E in D:
        M=defaultdict(F)
        for i in E.keys()&H.keys():
            j,V=E[i];k,W=H[i]
            if j==k:continue
            R=A[i].copy();R[j]=V;R[k]=W
            for (p,a),(q,b),(r,c) in product(*(U.items() for U in R)):M[p,q,r]+=r0[i]*a*b*c
        cols.append({k:v for k,v in M.items() if v})
    rows=set().union(*(m.keys() for m in cols));Q=[[C.get(k,0) for C in cols] for k in sorted(rows)];K=kernel(Q,len(D))
    result=dict(shape=shape,source=s['source'],terms=s['pinned_terms'],mixed_parameters=len(D),pure_parameters=1,
     cross_coefficient_rows=len(rows),cross_col_ranks=len(D)-len(K),cross_col_sizes=[len(C) for C in cols],compatible_directions=[list(map(str,k)) for k in K])
    (HERE/'d27-E20-pure-hidden-v-mixed-compatibility.json').write_text(json.dumps(result,indent=2))
    print(result,'sec',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
