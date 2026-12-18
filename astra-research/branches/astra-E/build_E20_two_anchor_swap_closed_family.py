"""Close the exact mixed edge deformation under permutation of its two ordinary vertices."""
from collections import Counter
from fractions import Fraction as F
import gzip,json
from pathlib import Path
from time import perf_counter
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();d=27;s=json.load(open(HERE/'d27-E20-two-anchor-edge-exact-family.json'));I=set(s['ids']);L=trace_post_e20(d);R=remaining(d)
    loc={L[i][0]:i for i in I};perm=[];U=[]
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f);G={i:read(L0) for i,L0 in enumerate(f) if i in I}
    D=[{i:(j,{k:F(x) for k,x in H}) for i,j,H in v} for v in s['directions']]
    def vtx(a):return 11-a if a in (5,6) else a
    for i in range(3):
        j=(i+1)%3;Z=[{a:k for k,a in enumerate(r)} for r in R]
        def swap(z):
            k,a=divmod(z,d);return k*d+vtx(a)
        perm.append([Z[i][swap(a)]*len(R[j])+Z[j][swap(b)] for a in R[i] for b in R[j]])
    for V in D:
        Y={}
        for i,(j,H) in V.items():
            ty,Q,z=L[i][0];k=loc[(ty,tuple(vtx(a) for a in Q),z)]
            a,b=G[i],G[k];M=[{perm[l][p]:u for p,u in a[1][l]} for l in range(3)];products=a[0];ratios=[]
            for l,W in enumerate(b[1]):
                X=dict(W);p,u=next(iter(X.items()));m=F(M[l][p],u)
                assert X.keys()==M[l].keys() and all(X[p]*m==x for p,x in M[l].items())
                ratios.append(m);products*=m
            assert products==b[0]
            Y[k]=(j,{perm[j][u]:v/ratios[j] for u,v in H.items()})
        U.append(Y)
    E=D+U;S=sorted(set((i,j,k) for W in E for i,(j,D0) in W.items() for k,v in D0.items()))
    X=[[V.get(i,(-1,{}))[1].get(k,0) if V.get(i,(-1,{}))[0]==j else 0 for i,j,k in S] for V in E]
    Y=[];rank=0
    for V,q in zip(E,X):
        G0,Y0=exact_rows(Y+[q])
        if len(G0)>rank:Y.append(q);rank+=1
        else:continue
    V=[]
    for q,R0 in zip(X,E):
        if q in Y:V.append(R0)
    # Independent directions can share a term only in its single varying factor.
    for i in I:assert len({u[i][0] for u in V if i in u})<=1
    s.update(degrees=len(V),original_directions=len(D),swap_closed=True,original_rank=rank,variable_terms=len(set().union(*(v.keys() for v in V))),
             directions=[[[i,k,[[u,str(v)] for u,v in sorted(P.items())]] for i,(k,P) in sorted(d.items())] for d in V])
    (HERE/'d27-E20-two-anchor-edge-swap-closed-family.json').write_text(json.dumps(s,indent=2))
    print('independent swap-closed parameters',len(V),'variable terms',s['variable_terms'],'seconds',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
