"""Look for new tangent moves after coupling an ordinary edge pair and a fixed-vertex triangle."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as F
import gzip,json
from pathlib import Path
from time import perf_counter
from merge_weighted_pairs_exact import load,read,norm
from scout_one_vertex_pair_kernels import trace_post_e20
from obstruction_collision_packet_ranks import fixed_basis,P,witness
from abstract_bulk_Jacobian_sparse import sparse_add
from orbit_dependency_transport import recon
HERE=Path(__file__).resolve().parent

def tangent(B,scaled=False):
    t0=perf_counter();R=[fixed_basis(B,j)[1] for j in range(3)];D=[{r:i for i,r in enumerate(S)} for S in R]
    T=[]
    for w,V in B:
        X=[]
        for j,F0 in enumerate(V):
            U,s=norm(tuple((D[j][i],v) for i,v in F0 if i in D[j]));X.append(U);w*=s
        T.append((w,*X))
    dims=list(map(len,R));r=len(T);n=sum(dims);offs=[0,dims[0],dims[0]+dims[1]]
    J=defaultdict(dict)
    for i,(w,*V) in enumerate(T):
        w=1 if scaled else w.numerator*pow(w.denominator,-1,P)%P
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3
            for z in range(dims[j]):
                col=n*i+offs[j]+z;W=[0,0,0];W[j]=z
                for (u,s),(v,t) in product(V[a],V[b]):
                    W[a]=u;W[b]=v;p=(W[0]*dims[1]+W[1])*dims[2]+W[2]
                    q=w*s*t%P
                    if q:J[p][col]=q
    M={}
    for q in sorted(J.values(),key=len):sparse_add(M,q)
    G={};cnt=Counter()
    for i,(w,*V) in enumerate(T):
        for j in (0,1):
            E0={n*i+offs[j]+q:x%P for q,x in V[j]};E0.update({n*i+offs[2]+q:-x%P for q,x in V[2]})
            assert sparse_add(G,E0) is not None;cnt['gauges']+=1
    for j in range(3):
        F0=defaultdict(list);a,b=(j+1)%3,(j+2)%3
        for i,(w,*V) in enumerate(T):F0[V[j]].append(i)
        for Q in F0.values():
            if len(Q)<2:continue
            for i,h in combinations(Q,2):
                for i0,h0 in ((i,h),(h,i)):
                    X,Y=T[i0],T[h0];q=X[0]/Y[0];w=1 if scaled else q.numerator*pow(q.denominator,-1,P)%P
                    V={n*i0+offs[a]+q:x%P for q,x in Y[a+1]};V.update({n*h0+offs[b]+q:-w*x%P for q,x in X[b+1]})
                    s=sparse_add(G,V);cnt['flip_attempts']+=1;cnt['independent_flips']+=s is not None
    d=n*r-len(M);rank0=len(G);start=len(G)
    print(r,'matrix',len(J),n*r,'nonzero',sum(map(len,J.values())),'rank',len(M),'kernel',d,'known',start,'extra',d-start,'time',round(perf_counter()-t0,1),flush=True)
    U=[];free=[];Q=sorted(set(range(n*r))-set(M));M0=sorted(M.items(),reverse=True)
    for j in Q:
        V={j:1}
        for k,R0 in M0:
            s=sum(v*V.get(q,0) for q,v in R0.items() if q!=k)%P
            if s:V[k]=-s%P
        if sparse_add(G,V) is not None:U.append(sorted(V.items()));free.append(j)
        if len(G)==d:break
    return dict(shape=dims,axes=R,variables=n*r,nullity_upper=d,elementary_span=start,excess=d-start,unlifted_proposals=U,free_columns=free),T

def run():
    T=trace_post_e20(27);C={5,6};g={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    groups={a:[i for i,(t,s) in enumerate(T) if t[0].startswith('triangle') and set(t[1])==C|{a}] for a in (0,1,2,3,4,26,27)}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';ID=set(g)|{i for s in groups.values() for i in s}
    with gzip.open(p,'rt') as s:load(s);W={j:read(L) for j,L in enumerate(s) if j in ID}
    records=[]
    for a,items in groups.items():
        I=list(g)+items;B=[W[i] for i in I];Z,_=tangent(B)
        print('anchor',a,'rank lower',witness(B)['lower'],'tangent proposals',[len(x) for x in Z['unlifted_proposals']],flush=True)
        records.append(dict(anchor=a,ids=I,terms=len(I),tangent_data=Z))
        (HERE/'d27-E20-edge-plus-anchored-triangle-tangents.json').write_text(json.dumps(records,indent=2))
if __name__=='__main__':run()
