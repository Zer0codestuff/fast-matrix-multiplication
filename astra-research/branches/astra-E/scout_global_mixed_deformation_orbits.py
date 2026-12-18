"""One orbit-augmented pair map for the four-parameter mixed edge directions."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read,norm,normalize
from scout_one_vertex_pair_kernels import trace_post_e20
from scout_multimarked_orbit_pair_kernel import reads,coords,one
from replay_global_pair_kernel import remaining
from orbit_dependency_transport import active_order
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();d=27;N='49x54x53_m60246_Q_global_marked_drop';B=json.load(open(HERE/'d27-E20-two-anchor-edge-exact-family.json'));I=set(B['ids']);L=trace_post_e20(d);R=remaining(d)
    with gzip.open(HERE/(N+'.txt.gz'),'rt') as s:shape,n=load(s);G={i:read(E)[1] for i,E in enumerate(s) if i in I}
    Q,S=reads(d,N,0);Q0=len(Q);D=coords(d,S);out=[]
    perm=[]
    for j in range(3):
        h=(j+1)%3;I0=[{a:i for i,a in enumerate(r)} for r in R]
        def swap(a):
            k,u=divmod(a,d);return k*d+(11-u if u in (5,6) else u)
        perm.append([I0[j][swap(a)]*len(R[h])+I0[h][swap(b)] for a in R[j] for b in R[h]])
    for r in range(3):
        aux={}
        for p,F0 in enumerate(B['directions']):
            for i,j,H in F0:
                if j==r:continue
                raw,t=L[i];ord0=active_order(raw,d);assert set(ord0)=={5,6},(raw,ord0)
                V=list(G[i]);w,H0=normalize({k:F(x) for k,x in H});V[j]=tuple(H0)
                if tuple(ord0)==(6,5):V=[tuple(sorted((perm[k][i],v) for i,v in W)) for k,W in enumerate(V)]
                U0=[norm(W)[0] for W in V];h,k=(r+1)%3,(r+2)%3
                key=(U0[h],U0[k]);name=('aux',t,j,p)
                # Same pair columns may be supplied by several directions.
                if key not in aux:aux[key]=(name,U0,i,420)
        A=Q+list(aux.values());X=one(r,A,D,10000019,0)
        X.update(original_columns=Q0,added_auxiliary_orbits=len(aux),aux_names=[t[0] for t in aux.values()])
        print({k:v for k,v in X.items() if not isinstance(v,list)},'sec',round(perf_counter()-t0,1),flush=True)
        out.append(X);(HERE/'d27-global-mixed-deformation-augmented-orbit-kernels.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
