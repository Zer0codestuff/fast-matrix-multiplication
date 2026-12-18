"""Exact affine-path tests on edge + one anchored triangle."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json,sys
from edge_pair_collision_beam import canonical,delta,exchanges,merge
from obstruction_collision_packet_ranks import basis,P
from orbit_dependency_transport import recon
import scout_edge_plus_anchored_triangles as S0
import abstract_bulk_Jacobian_sparse as SJ
from explore_edge_fibre_linear_paths import pair_kernel_reduction,critical
from merge_weighted_pairs_exact import load,read
HERE=Path(__file__).resolve().parent

def coefficients(T,V):
    Z=[defaultdict(F) for j in range(3)]
    for i,(w,*A) in enumerate(T):
        for r in product((0,1),repeat=3):
            s=sum(r)
            if not s:continue
            R=[A[j] if not r[j] else V[i][j] for j in range(3)]
            S=[[(k,v) for k,v in enumerate(f) if v] for f in R]
            for (p,a),(q,b),(r0,c) in product(*S):Z[s-1][p,q,r0]+=w*a*b*c
    return [sum(bool(u) for u in C.values()) for C in Z]

def clean_gauges(T,V):
    out=[]
    for (_, *A),D in zip(T,V):
        W=[list(u) for u in D];rates=[]
        for u,v in zip(A,D):
            j=next(j for j,x in enumerate(u) if x);t=F(v[j],u[j])
            rates.append(t if all(a*t==b for a,b in zip(u,v)) else None)
        keep=next((k for k,t in enumerate(rates) if t is None),0)
        for k,r in enumerate(rates):
            if k!=keep and r is not None:
                W[k]=[F(0)]*len(A[k]);W[keep]=[a+r*b for a,b in zip(W[keep],A[keep])]
        out.append(W)
    return out

def run():
    data=json.load(open(HERE/'d27-E20-edge-plus-anchored-triangle-tangents.json'));data=[q for q in data if q['anchor'] in (2,3)]
    ID={i for q in data for i in q['ids']};p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';t0=perf_counter()
    with gzip.open(p,'rt') as s:load(s);base={j:read(L) for j,L in enumerate(s) if j in ID}
    records=[]
    for q in data:
        B=[base[i] for i in q['ids']];modules=[]
        primes=(10000019,10000079,10000103,10000121)
        for p in primes:
            S0.P=SJ.P=p;Z,T0=S0.tangent(B,scaled=True)
            modules.append(dict(zip(Z['free_columns'],map(dict,Z['unlifted_proposals']))))
        assert all(m.keys()==modules[0].keys() for m in modules),[list(m) for m in modules]
        S0.P=SJ.P=P
        dims=Z['shape'];kdim=max(dims);n=sum(dims);T=[]
        for w,*U in T0:
            V=[]
            for j,W in enumerate(U):
                S=dict(W);V.append(tuple(S.get(i,0) for i in range(kdim)))
            T.append((w,*V))
        V=[]
        for h in modules[0]:
            X={}
            for i in set().union(*(m[h].keys() for m in modules)):
                w=0;p0=1
                for m,p in zip(modules,primes):
                    w+=p0*((m[h].get(i,0)-w)*pow(p0,-1,p)%p);p0*=p
                X[i]=recon(w,p0)
            if not all(q is not None for q in X.values()):
                print('no rational lift',len(X),flush=True);continue
            U=[]
            for i,(w,*A) in enumerate(T):
                b=0;y=[]
                for j in range(3):
                    y.append(tuple(X.get(i*n+b+l,F(0))/w if l<dims[j] else F(0) for l in range(kdim)));b+=dims[j]
                U.append(y)
            assert not coefficients(T,U)[0]
            V.append(clean_gauges(T,U))
        WV=[]
        for v in V:
            r=coefficients(T,v);print('anchor',q['anchor'],'proposal residuals',r,'support',sum(sum(map(bool,u)) for R in v for u in R),flush=True)
            WV.append((r,v))
        exact_dirs=[v for r,v in WV if not any(r)]
        if len(exact_dirs)>=2:
            X,Y=exact_dirs[:2]
            M=[[[a+b for a,b in zip(u,v)] for u,v in zip(P,Q)] for P,Q in zip(X,Y)]
            N=[[[a-b for a,b in zip(u,v)] for u,v in zip(P,Q)] for P,Q in zip(X,Y)]
            assert not any(coefficients(T,M)) and not any(coefficients(T,N))
            (HERE/f"E20-mixed-anchor{q['anchor']}-exact-plane.json").write_text(json.dumps(dict(ids=q['ids'],anchor=q['anchor'],factor_axes=Z['axes'],
             terms=[[str(w),*X] for w,*X in T],directions=[[[list(map(str,v)) for v in U] for U in R] for R in exact_dirs]),indent=2))
        if len(V)>1:
            for K in product(range(-2,3),repeat=len(V)):
                if not any(K) or sum(bool(x) for x in K)<2:continue
                Y=[[tuple(sum(a*v[i][j][h] for a,v in zip(K,V)) for h in range(kdim)) for j in range(3)] for i in range(len(T))]
                Y=clean_gauges(T,Y);r=coefficients(T,Y)
                assert not r[0]
                if not any(r):WV.append((r,Y));print('anchor',q['anchor'],'combination',K,'exact line',flush=True)
        for r,v in WV:
            if any(r):continue
            D=[[(T[i][j+1],v[i][j]) for j in range(3)] for i in range(len(T))]
            S=critical(D)|{F(h,k) for k in (1,2) for h in (1,-1,2,-2)}
            print('rational candidates',sorted(map(str,S)),flush=True)
            for x in S:
                Y=canonical((w,*[tuple(a+x*b for a,b in zip(A,V0)) for A,V0 in D[i]]) for i,(w,*V) in enumerate(T))
                W=Y if len(Y)<len(T) else merge(Y) or pair_kernel_reduction(Y)
                if W:
                    assert not delta(T,W);path=HERE/f'E20-mixed-anchor{q["anchor"]}-rank-{len(W)}.json'
                    path.write_text(json.dumps(dict(ids=q['ids'],anchor=q['anchor'],factor_axes=Z['axes'],rank=len(W),terms=[[str(w),*X] for w,*X in W]),indent=2));print('EXACT RANK DROP',q['anchor'],len(W),flush=True);return
        records.append(dict(anchor=q['anchor'],tangent_excess=Z['excess'],residuals=[r for r,v in WV],paths=sum(not any(r) for r,v in WV)))
        (HERE/'d27-E20-mixed-tangent-lifts.json').write_text(json.dumps(records,indent=2))
    print('done',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
