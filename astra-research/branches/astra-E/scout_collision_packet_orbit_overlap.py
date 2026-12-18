"""Look for fixed correction directions shared by orbit copies of small packets."""
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,json,sys
from pathlib import Path
from merge_weighted_pairs_exact import load,read
from rankone_slice_locus_packets import exact_rows,kernel
from scout_one_vertex_pair_kernels import trace_post_e20
HERE=Path(__file__).resolve().parent


def basis(V):
    D=sorted({i for x in V for i in x});Z,B=exact_rows([[x.get(i,0) for i in D] for x in V]);return [dict((i,x) for i,x in zip(D,z,strict=True) if x) for z in Z]


def intersect(A,B):
    n=len(A);D=sorted({i for x in A+B for i in x});X=[[z.get(i,0) for z in A]+[-z.get(i,0) for z in B] for i in D];K=kernel(X,len(A)+len(B));
    return [dict((i,z) for i in D if (z:=sum(x*t.get(i,0) for x,t in zip(u[:n],A,strict=True)))) for u in K]


def analyze(p):
    d=27;F0=trace_post_e20(d);name=Path(p).name.removesuffix('.txt.gz');L=json.load(open(HERE/(name+'-koszul-packet-rank-obstructions.json')));V=[r for r in L if len(r['ids'])<=7 and r['koszul_lower']<len(r['ids'])];G=defaultdict(list)
    for r in V:
        k=tuple(sorted(F0[i][1] for i in r['ids']));G[k].append(r)
    B={i for rows in G.values() if len(rows)>2 for r in rows[:4] for i in r['ids']};X={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in B:X[i]=read(L)
    ans=[]
    for key,R in sorted(G.items(),key=lambda z:-len(z[1])):
        if len(R)<3:continue
        rows=[r['ids'] for r in R[:4]];Q0=[];Q=[]
        for k in range(3):
            W=[basis([dict(X[i][1][k]) for i in h]) for h in rows];U=W[0];dims=[]
            for T in W[1:]:U=intersect(U,T);dims.append(len(U))
            Q0.append(dims);Q.append([[[j,str(x)] for j,x in sorted(t.items())] for t in U]);
        ids=R[0]['ids'];orig=[F0[i][0] for i in ids];q=dict(count=len(R),span_dims=R[0]['span_dims'],packet_size=len(ids),intersections=Q0,common_bases=Q,example_ids=ids,example_raw_tags=orig)
        print(q['count'],q['span_dims'],q['intersections'],flush=True);ans.append(q)
    (HERE/(name+'-collision-packet-overlaps.json')).write_text(json.dumps(ans,indent=2))

if __name__=='__main__':analyze(sys.argv[1])
