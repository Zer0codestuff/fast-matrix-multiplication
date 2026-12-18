"""Compare true old-span overlaps with pure auxiliary dependencies on the mixed family."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
from obstruction_collision_packet_ranks import basis,P
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def run():
    S=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=S['ids'];Y={i:k for k,i in enumerate(I)};d=27;L=trace_post_e20(d);R=remaining(d)
    loc={L[i][0]:i for i in I};perm=[]
    with gzip.open(HERE/S['source'],'rt') as f:shape,n=load(f);G={i:read(L0) for i,L0 in enumerate(f) if i in Y}
    def vtx(a):return 11-a if a in (5,6) else a
    for i in range(3):
        j=(i+1)%3;Z=[{a:k for k,a in enumerate(r)} for r in R]
        def swap(z):
            k,a=divmod(z,d);return k*d+vtx(a)
        perm.append([Z[i][swap(a)]*len(R[j])+Z[j][swap(b)] for a in R[i] for b in R[j]])
    orb=json.load(open(HERE/'d27-global-mixed-deformation-augmented-orbit-kernels.json'))
    B=json.load(open(HERE/'d27-E20-eight-parameter-edge-family-pair-kernel-pencil.json'))
    out=[]
    for j in range(3):
        K=[]
        for i in I:
            ty,Q,z=L[i][0];Q=tuple(vtx(a) for a in Q)
            k=loc.get((ty,Q,z))
            if k is None and ty=='triangle_cube':
                k=next(loc[(ty,Q[h:]+Q[:h],z)] for h in range(3) if (ty,Q[h:]+Q[:h],z) in loc)
            W=F(1)
            for a in ((j+1)%3,(j+2)%3):
                X={perm[a][p]:u for p,u in G[i][1][a]};V=dict(G[k][1][a]);u=next(iter(X));q=F(X[u],V[u]);assert X.keys()==V.keys() and all(q*v==X[u] for u,v in V.items());W*=q
            K.append((Y[k],W))
        U=[]
        for row in B[j]['kernel_coefficients']:
            X=list(map(F,row));V=X.copy()
            for u,(k,w) in enumerate(K):V[k]+=w*X[u]
            U.append(V)
        locr=len(exact_rows(U)[0]);O=orb[j];V=[{tuple([p[0],tuple(p[1]),tuple(p[2])]):c for p,c,raw,m in q['tags'] if p[0]!='aux'} for q in O['candidates']]
        S0=sorted(set().union(*(o.keys() for o in V)));globalr=len(basis([[q.get(s,0) for s in S0] for q in V]))
        obj=dict(mode=j,single_packet_overlap=B[j]['intersection_dim'],local_invariant_overlap=locr,global_augmented_nullity=O['nullity'],
            global_old_projection_rank=globalr,global_aux_only_rank=O['nullity']-globalr,aux_orbits=O['added_auxiliary_orbits'])
        out.append(obj);print(obj,flush=True)
    (HERE/'d27-global-mixed-deformation-old-projection-audit.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
