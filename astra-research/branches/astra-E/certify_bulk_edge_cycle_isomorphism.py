"""Identify edge packets with a fixed eight-variable cyclic tensor by exact factor maps."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from rankone_slice_locus_packets import exact_rows
from obstruction_collision_packet_ranks import P,basis
HERE=Path(__file__).resolve().parent

V=[(1,0,0,0,0,0,0,0),(0,1,0,0,0,0,0,0),(0,0,1,0,0,0,0,0),(0,0,0,1,0,0,0,0),
   (0,0,0,0,1,0,0,0),(0,0,0,0,0,1,0,0),(0,0,0,0,0,0,1,0),(0,0,0,0,0,0,0,1)]
U,v,w,s,t,p,q,n=V
minus=lambda v:tuple(-u for u in v)
k=tuple(a+b+c for a,b,c in zip(p,v,U))
raw=((U,v,w),(minus(U),s,t),(p,q,k),(minus(p),n,s))

def analyze(pairs):
    X=[]
    for j in range(3):
        F0=[dict(t[j]) for w,t in pairs];Y=sorted({k for D in F0 for k in D})
        W=[[a.get(y,0) for a in F0] for y in Y]
        X.append(W)
    return X

def run():
    T=trace_post_e20(27);C={5,6};D={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:load(s);Q={j:read(L) for j,L in enumerate(s) if j in D}
    ids=[sorted((i for i,t in D.items() if t[1]==e),key=lambda i:D[i][2][0]) for e in ((5,6),(6,5))]
    B=[analyze([Q[i] for i in g]) for g in ids];out=[]
    for h,G in enumerate(B):
        H=[]
        for j,W in enumerate(G):
            A=[[raw[r][(z+j)%3][a] for r,z in product(range(4),range(3))] for a in range(8)]
            b,br=exact_rows(W);a,ar=exact_rows(A);c,cr=exact_rows(W+A)
            h0=[len(a),len(b),len(c)];H.append(h0)
        weights=[str(Q[i][0]) for i in ids[h]]
        out.append(dict(ids=ids[h],row_span_profiles=H,weights=weights))
        print(h,H,weights,flush=True)
    X=analyze([Q[i] for g in ids for i in g]);r=[len(exact_rows(W)[0]) for W in X]
    print('both orient',r,flush=True)
    full=[]
    for j,M in enumerate(X):
        B=[k for k in range(24) if (k+j)%3 != (2 if k%12<6 else 1)]
        W=[k for k in range(24) if k not in B]
        X0=len(exact_rows([[a[k] for k in B] for a in M])[0]);Y0=len(exact_rows([[a[k] for k in W] for a in M])[0])
        full.append(dict(axis=j,base=X0,unique=Y0,intersection=X0+Y0-r[j]))
    print('both orient dimensions',full,flush=True)
    (HERE/'d27-bulk-edge-cycle-isomorphism.json').write_text(json.dumps(dict(cases=out,both_orientation_ranks=r,both_orientation_split=full),indent=2))
if __name__=='__main__':run()
