"""Find new rank-one matrix factors in the mixed affine family for oblique axis cuts."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations,permutations
from pathlib import Path
from time import perf_counter
import gzip,json
from sympy import symbols,Poly,QQ,groebner,solve_poly_system,factor
from merge_weighted_pairs_exact import load,read
from replay_global_pair_kernel import remaining
from obstruction_collision_packet_ranks import basis,P
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();d=27;s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=set(s['ids']);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f);G={i:read(L0) for i,L0 in enumerate(f) if i in I}
    D=defaultdict(list)
    for p,V in enumerate(s['directions']):
        for i,j,H in V:D[i,j].append((p,{k:F(v) for k,v in H}))
    def ev(v):v=F(v);return v.numerator*pow(v.denominator,-1,P)%P
    out=[]
    for (i,j),C in sorted(D.items()):
        j1=(j+1)%3;a,b=shape[j],shape[j1];F0=dict(G[i][1][j]);F1=[F0]+[v for p,v in C];m=len(C)
        X=[[{k:v.get(s*b+k,0) for k in range(b)} for s in range(a)] for v in F1]
        A=[[ev(X[l][r][k]) for l in range(m+1) for k in range(b)] for r in range(a)]
        B=[[ev(X[l][r][k]) for l in range(m+1) for r in range(a)] for k in range(b)]
        R=basis(A);S=basis(B)
        Z=[[tuple(F(H.get(r*b+k,0)) for H in F1) for k in S] for r in R]
        xs=symbols(f'x:{m}');xx=[1,*xs]
        # Rank one on independent row/column restrictions is equivalent
        # provided the linear spans used for reprojection are correct.
        terms=[];limited=None
        for r,q in combinations(range(len(R)),2):
            for k,l in combinations(range(len(S)),2):
                U,V,W,H=Z[r][k],Z[r][l],Z[q][k],Z[q][l]
                q0=sum((u*h-v*w)*x*y for x,u,v in zip(xx,U,V) for y,w,h in zip(xx,W,H))
                if not q0:continue
                q0=Poly(q0,*xs,domain=QQ)
                if q0.total_degree()==0:
                    if q0:
                        limited=dict(witness='nonzero constant minor',rows=(R[r],R[q]),cols=(S[k],S[l]),value=str(q0.as_expr()));break
                else:terms.append(q0.monic().as_expr())
            if limited:break
        row=dict(term=i,mode=j,parameters=[p for p,v in C],effective_shape=(len(R),len(S)))
        if limited:
            row|=limited
        else:
            G0=groebner(sorted(set(terms),key=str),*xs,domain=QQ)
            S0=solve_poly_system(list(G0),*xs) if G0.is_zero_dimensional else None
            row.update(witness='unit ideal' if list(G0)==[1] else 'locus',basis=list(map(str,G0)),solutions=[list(map(str,q)) for q in S0] if S0 else [])
        print(row,'seconds',round(perf_counter()-t0,1),flush=True);out.append(row)
    (HERE/'d27-E20-eight-parameter-oblique-rank-one-tests.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
