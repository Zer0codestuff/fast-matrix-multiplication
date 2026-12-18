"""Common 13-dimensional model of the two opposite ordinary edges."""
from fractions import Fraction as F
from collections import Counter
import gzip,json
from pathlib import Path
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent
E=[tuple(int(i==j) for j in range(13)) for i in range(13)]
u,v,s,p,U,V,P,w,W,q,Q,t,n=E
add=lambda *v:tuple(map(sum,zip(*v)))
neg=lambda v:tuple(-x for x in v)
D=add(u,v,neg(U),neg(V));S=add(s,neg(D));K=add(p,u,v);L=add(P,U,V)
T,N=add(n,D),add(t,D)
TR=((u,v,w),(neg(u),s,t),(p,q,K),(neg(p),n,s),(U,V,W),(neg(U),S,T),(P,Q,L),(neg(P),N,S))
SCALABLE={(0,2),(2,1),(4,2),(6,1)}

def abstract():
    return [(F(1),tuple(TR[i][(k+j)%3] for j in range(3))) for i in range(8) for k in range(3)]

def certify():
    d=27;T0=trace_post_e20(d);C={5,6};g={i:t for i,(t,s) in enumerate(T0) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';J=sorted(g,key=lambda j:(g[j][1],g[j][2][0]))
    with gzip.open(p,'rt') as s:load(s);Z={j:read(L) for j,L in enumerate(s) if j in g}
    F0=[Z[i] for i in J];I=abstract();profile=[]
    for j in range(3):
        F1=[dict(V[j]) for w,V in F0];Y=sorted({i for g in F1 for i in g})
        U=[[g.get(i,0)*(a if (k//3,(k+j)%3) in SCALABLE else 1) for k,((a,_),g) in enumerate(zip(F0,F1))] for i in Y]
        V=[[X[j][i] for a,X in I] for i in range(13)]
        z=[len(exact_rows(A)[0]) for A in (U,V,U+V)];profile.append(z)
    print(J,profile,flush=True)
    (HERE/'d27-bulk-edges-abstract-isomorphism.json').write_text(json.dumps(dict(ids=J,exact_row_spaces=profile,abstract_term_count=len(I),special_scaled=sorted(SCALABLE)),indent=2))
    assert all(x==[13,13,13] for x in profile)
if __name__=='__main__':certify()
