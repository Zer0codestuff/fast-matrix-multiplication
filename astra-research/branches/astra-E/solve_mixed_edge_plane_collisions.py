"""Find rational rank-changing points on certified anchored edge experimental planes."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from pathlib import Path
from time import perf_counter
from random import Random
import json
from sympy import symbols,Poly,QQ,groebner,gcd,solve_poly_system,solve,linsolve
from edge_pair_collision_beam import canonical,delta,merge
from rankone_slice_locus_packets import exact_rows
from explore_edge_fibre_linear_paths import pair_kernel_reduction
HERE=Path(__file__).resolve().parent
a,b=symbols('a b');B0=(1,a,b,a*a,a*b,b*b)

def wedge(A,B):
    P=[]
    for i,j in combinations(range(len(A)),2):
        u,v,w=A[i];x,y,z=B[j];u0,v0,w0=A[j];x0,y0,z0=B[i]
        Q=(u*x-u0*x0,u*y+v*x-u0*y0-v0*x0,u*z+w*x-u0*z0-w0*x0,v*y-v0*y0,v*z+w*y-v0*z0-w0*y0,w*z-w0*z0)
        if any(Q):P.append(Q)
    return exact_rows(P)[0]

def eval0(T,D,X,Y):
    return canonical((w,*[tuple(u+a*X+b*Y for u,a,b in W) for W in E]) for (w,*A),E in zip(T,D))

def rational_points(P):
    S=[sum(q*h for q,h in zip(z,B0)) for z in P if any(z)]
    if not S:return set()
    G=groebner(S,a,b,domain=QQ)
    if len(G)==1 and G[0]==1:return set()
    out=set()
    if G.is_zero_dimensional:
        try:R=solve_poly_system(list(G),a,b)
        except NotImplementedError:return set()
        for u,v in (R or []):
            if u.is_Rational and v.is_Rational:out.add((F(int(u.p),int(u.q)),F(int(v.p),int(v.q))))
    else:
        for x,y in permutations((a,b),2):
            for h in range(-4,5):
                R=groebner([g.subs(x,h) for g in G],y,domain=QQ)
                if len(R)!=1:continue
                for z in Poly(R[0],y,domain=QQ).ground_roots():
                    v=F(int(z.p),int(z.q));out.add((F(h),v) if x==a else (v,F(h)))
    return out

def run(anchor):
    obj=json.load(open(HERE/f'E20-mixed-anchor{anchor}-exact-plane.json'));T=[(F(w),*X) for w,*X in obj['terms']]
    V=[[list(map(F,Y)) for Y in X] for X in obj['directions'][0]];W=[[list(map(F,Y)) for Y in X] for X in obj['directions'][1]]
    D=[[[tuple(q) for q in zip(U,VV,WW)] for U,VV,WW in zip(X,Y,Z)] for (w,*X),Y,Z in zip(T,V,W)]
    out=[];P0=set();Q0=set();t0=perf_counter();data=[];pairs=Counter()
    for i,E in enumerate(D):
        for j,W0 in enumerate(E):
            U=exact_rows(W0)[0];r=rational_points([u+[0,0,0] for u in U])
            if r:out.append(('vanish',i,j,sorted(map(str,r))));P0.update(r)
    for i,h in combinations(range(len(D)),2):
        V=[wedge(D[i][j],D[h][j]) for j in range(3)]
        if not any(V):raise ArithmeticError('duplicate terms')
        for k,r in combinations(range(3),2):
            if not (V[k] or V[r]):raise ArithmeticError('prior repeated pair')
            S=exact_rows(V[k]+V[r])[0];P1=rational_points(S);pairs['pair conditions']+=1
            if P1:out.append(('merge',i,h,k,r,sorted(map(str,P1))));P0.update(P1)
        for j,W0 in enumerate(V):
            if W0:
                P1=rational_points(W0);Q0.update(P1)
                if P1:pairs['new factor condition samples']+=1
    print('critical candidates',len(P0),'single collisions',len(Q0),pairs,'seconds',round(perf_counter()-t0,1),flush=True)
    for x,y in sorted(P0|Q0):
        U=eval0(T,D,x,y);W=U if len(U)<len(T) else merge(U) or pair_kernel_reduction(U)
        if W:
            assert len(W)<len(T) and not delta(T,W)
            print('EXACT RANK DROP',anchor,x,y,len(W),flush=True)
            data.append(dict(anchor=anchor,x=str(x),y=str(y),rank=len(W),factor_axes=obj['factor_axes'],ids=obj['ids'],terms=[[str(w),*X] for w,*X in W]))
    (HERE/f'd27-E20-mixed-anchor{anchor}-plane-collisions.json').write_text(json.dumps(dict(solution_counts=dict(pair_or_vanish=len(P0),single=len(Q0)),data=data,details=out,counts=pairs),indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
