"""Lift two exact mixed planes into one four-parameter, 56-product physical family."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
import gzip,json
from flint import fmpq_mat,fmpq
from merge_weighted_pairs_exact import load,read,norm
from obstruction_collision_packet_ranks import basis
from solve_mixed_tangent_paths import coefficients
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])

def lin(A,w):
    out=defaultdict(F)
    for X,a in zip(A,w):
        if a:
            for i,v in X:out[i]+=a*v
    return {i:v for i,v in out.items() if v}

def run():
    t0=perf_counter();B=[json.load(open(HERE/f'E20-mixed-anchor{a}-exact-plane.json')) for a in (2,3)];I={k for Q in B for k in Q['ids']};assert len(I)==56
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:shape,n=load(s);G={i:read(L) for i,L in enumerate(s) if i in I}
    D=[{} for z in range(4)]
    for j,Q in enumerate(B):
        ids=Q['ids'];E=[G[i] for i in ids];T=[(F(w),*X) for w,*X in Q['terms']]
        RR=Q['factor_axes'];V=[[[list(map(F,Y)) for Y in X] for X in W] for W in Q['directions']]
        assert len(V)==2
        assert all(not any(coefficients(T,u)) for u in V)
        U0=[[[a+b for a,b in zip(u,v)] for u,v in zip(P,Q0)] for P,Q0 in zip(*V)]
        U1=[[[a-b for a,b in zip(u,v)] for u,v in zip(P,Q0)] for P,Q0 in zip(*V)]
        assert not any(coefficients(T,U0)) and not any(coefficients(T,U1))
        for k,r in enumerate(RR):
            W=[dict(u[k]) for w,u in E];X=[[u.get(s,0) for u in W] for s in r];J=basis(list(zip(*X)));assert len(J)==len(r)
            Inv=mat([[u[i] for i in J] for u in X]).inv()
            Y=[E[i][1][k] for i in J]
            def lift(U):
                A=Inv*mat([[a] for a in U])
                return lin(Y,[F(int(A[i,0].numerator),int(A[i,0].denominator)) for i in range(len(r))])
            for i,FF in enumerate(W):
                assert lift([FF.get(s,0) for s in r])==FF
                W0=[FF.get(s,0) for s in r];_,g=norm(tuple((l,x) for l,x in enumerate(W0) if x))
                assert all(l*g==x for l,x in zip(T[i][1+k][:len(r)],W0))
                for b in range(2):
                    U=V[b][i][k][:len(r)]
                    if any(U):
                        P=lift([g*x for x in U]);assert P
                        assert ids[i] not in D[2*j+b]
                        D[2*j+b][ids[i]]=(k,P)
        print('anchor',Q['anchor'],'directions',[(len(U),sum(len(P) for k,P in U.values())) for U in D[2*j:2*j+2]],'seconds',round(perf_counter()-t0,1),flush=True)
    for i in I:
        J={d[i][0] for d in D if i in d};assert len(J)<=1
    obj=dict(shape=shape,source=p.name,ids=sorted(I),degrees=4,pinned_terms=56,variable_terms=len(set().union(*(d.keys() for d in D))),
             directions=[[[i,k,[[u,str(v)] for u,v in sorted(P.items())]] for i,(k,P) in sorted(d.items())] for d in D])
    (HERE/'d27-E20-two-anchor-edge-exact-family.json').write_text(json.dumps(obj,indent=2))
    print('full family',obj['pinned_terms'],'changing',obj['variable_terms'],'seconds',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
