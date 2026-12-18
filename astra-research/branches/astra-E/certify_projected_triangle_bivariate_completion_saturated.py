"""Can the two projected 2D rank-four chart families complete off-diagonals?"""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,permutations,combinations
from pathlib import Path
from time import perf_counter
import json
from sympy import symbols,Poly,QQ,Matrix,factor,groebner,sympify,cancel,lcm,solve_poly_system,prod
from sympy.polys.matrices import DomainMatrix
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();T0=abstract(3);X=list(product(range(4),permutations(range(3),2)));Y=[tuple(sorted(e)) for b,e in X];Q=tuple(sorted(set(Y)))
    V0={e for e in ((0,1),(1,2),(2,0))};T=[];E=[]
    for w,V in T0:
        if not all(X[i][1] in V0 for U in V for i,c in U):continue
        A=[tuple((i,c) for i,c in U if Y[i]!=Q[j]) for j,U in enumerate(V)]
        if all(A):T.append((w,A));E.append((w,*(dict(U) for U in V)))
    Ti=defaultdict(F)
    for w,*A in E:
        for (i,u),(j,v),(k,z) in product(*(a.items() for a in A)):Ti[i,j,k]+=w*u*v*z
    B,Tc=tangent(T,scaled=True)
    data=json.load(open(HERE/'abstract-projected-triangle-bivariate-rational-paths.json'));t,s=symbols('t s')
    out=[]
    for d,chart in enumerate(data):
        assert not chart['exact_rational_residual'];V=[[[sympify(w) for w in A] for A in K] for K in chart['rational_factors']]
        changed=[i for i,U in enumerate(V) if any(v.has(t) or v.has(s) for A in U for v in A)];assert len(changed)==4
        basis0=[sorted({k for i in changed for k,x in Tc[i][j+1]}) for j in range(3)]
        oldothers=[{k for i in range(len(T)) if i not in changed for k,x in Tc[i][j+1]} for j in range(3)]
        assert all(not set(a)&b and len(a)==3 for a,b in zip(basis0,oldothers))
        polypoles=set();records=[];G=None;present=set();polering=QQ.poly_ring(t,s)
        allp=Poly(prod({cancel(w).as_numer_denom()[1] for J in V for K in J for w in K}),t,s,domain=QQ);done=False
        for j in range(3):
            if done:break
            u,v=(j+1)%3,(j+2)%3;J=[i for i in range(len(X)) if X[i][1] in V0 and Y[i]==Q[j]]
            for a in J:
                if done:break
                W=[]
                for b,c in product(basis0[u],basis0[v]):
                    p,z=B['axes'][u][b],B['axes'][v][c]
                    if Y[a]==Y[p]==Y[z]:continue
                    Z=[0,0,0];Z[j]=a;Z[u]=p;Z[v]=z
                    W.append([V[i][u][b]*V[i][v][c] for i in changed]+[Ti[tuple(Z)]])
                if len(W)<5:continue
                for l in range(4):
                    D=lcm([cancel(w[l]).as_numer_denom()[1] for w in W]);polypoles.add(str(D));assert D
                    for w in W:w[l]=cancel(w[l]*D)
                for P in combinations(W,5):
                    p=Poly(polering.to_sympy(DomainMatrix.from_Matrix(Matrix(P)).convert_to(polering).det()),t,s,domain=QQ)
                    if not p:continue
                    while True:
                        h=p.gcd(allp)
                        if h.total_degree()==0:break
                        p=p.exquo(h)
                    g=p.monic().as_expr()
                    if g in present:continue
                    present.add(g);records.append(dict(mode=j,omitted_raw_coordinate=a,polynomial=str(factor(g))))
                    G=groebner([g,*list(G or [])],t,s)
                    # Continue all coordinates to obtain a short inspectable
                    # certificate, but don't reconstruct redundant minors.
                    if list(G)==[t,s] or len(G)==1 and G[0]==1:done=True;break
        assert G is not None
        R=solve_poly_system(list(G),t,s) if G.is_zero_dimensional else None
        o=dict(block=d,terms=changed,polynomial_poles=sorted(polypoles),groebner_basis=list(map(str,G)),zero_dimensional=G.is_zero_dimensional,
               algebraic_candidate_points=None if R is None else [list(map(str,q)) for q in R],conditions=records)
        out.append(o);print({k:v for k,v in o.items() if k!='conditions'},'conditions',len(records),'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/'abstract-triangle-bivariate-completions-saturated-certificate.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
