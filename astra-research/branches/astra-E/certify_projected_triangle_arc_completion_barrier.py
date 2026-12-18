"""Exact rational-function obstruction to completing the recovered projected arcs."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
from time import perf_counter
import json
from sympy import symbols,Poly,QQ,sympify
from sympy.polys.fields import field
from flint import fmpq,fmpq_mat
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
from obstruction_collision_packet_ranks import basis
HERE=Path(__file__).resolve().parent
K,t=field('t',QQ);x=symbols('t')

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])

def roots(q):
    p=Poly(q.as_expr(),x,domain=QQ)
    return {F(int(y.p),int(y.q)) for y in p.ground_roots()}

def tensor(T):
    D=defaultdict(F)
    for w,*A in T:
        S=[[(i,x) for i,x in U.items() if x] for U in A]
        for (i,u),(j,v),(k,z) in product(*S):D[i,j,k]+=w*u*v*z
    return {i:x for i,x in D.items() if x}

def find_witness(W,n,original_poles):
    B={};poles=set(original_poles);witness=None
    for i,V in enumerate(W):
        U=V.copy()
        for k,r in sorted(B.items()):
            c=U[k]
            if c:U=[a-c*b for a,b in zip(U,r)]
        h=next((k for k,u in enumerate(U[:n]) if u),None)
        if h is None:
            if U[-1]:
                r=roots(U[-1].numer);S=r|poles
                obj=dict(row_index=i,contradiction=str(U[-1]),numerator_roots=sorted(map(str,r)),poles=sorted(map(str,poles)),possible_rational_parameters=sorted(map(str,S)))
                if witness is None or len(S)<len(witness[0]):witness=S,obj
            continue
        p=U[h];poles|=roots(p.numer)|roots(p.denom);B[h]=[q/p for q in U]
    return witness

def run():
    t0=perf_counter();T0=abstract(3);X=list(product(range(4),permutations(range(3),2)));Y=[tuple(sorted(e)) for b,e in X];Q=tuple(sorted(set(Y)))
    V0={e for e in ((0,1),(1,2),(2,0))};T=[];E=[]
    for w,V in T0:
        if not all(X[i][1] in V0 for U in V for i,c in U):continue
        A=[tuple((i,c) for i,c in U if Y[i]!=Q[j]) for j,U in enumerate(V)]
        if all(A):T.append((w,A));E.append((w,*(dict(U) for U in V)))
    Ti=tensor(E);B,Tc=tangent(T,scaled=True)
    lifts=[]
    for j,S in enumerate(B['axes']):
        A=[dict(U[j]) for w,U in T];L=[[u.get(k,0) for u in A] for k in S];J=basis(list(zip(*L)));assert len(J)==len(S);M=mat([[q[i] for i in J] for q in L]).inv()
        W=sorted(set().union(*(A[i].keys() for i in J)));G=mat([[A[i].get(k,0) for i in J] for k in W])*M
        lifts.append((W,[[K(int(G[i,j].numerator))/int(G[i,j].denominator) for j in range(len(S))] for i in range(len(W))]))
    def lift(U):
        out=[]
        for (w,*A),Z in zip(Tc,U):
            R=[]
            for j,(W,M) in enumerate(lifts):
                rr=[sum((a*b for a,b in zip(R0,Z[j]) if a and b),K.zero) for R0 in M]
                R.append({k:v for k,v in zip(W,rr) if v})
            out.append((K(w.numerator)/w.denominator,*R))
        return out
    data=json.load(open(HERE/'abstract-projected-triangle-higher-order-paths.json'));out=[]
    for s in data:
        if s.get('exact_rational_residual',1):continue
        Y0=[[[K.from_expr(sympify(v)) for v in U] for U in Q0] for Q0 in s['rational_factors']]
        P=lift(Y0);original_poles=set().union(*(roots(v.denom) for A in Y0 for U in A for v in U));O=[sorted({i for i in range(len(X)) if X[i][1] in V0 and Y[i]==Q[j]}) for j in range(3)]
        R=[];W0=None
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3;A=sorted({i for i in range(len(X)) if X[i][1] in V0 and i not in O[a]});B0=sorted({i for i in range(len(X)) if X[i][1] in V0 and i not in O[b]})
            for u in O[j]:
                W=[]
                for x0,y0 in product(A,B0):
                    if Y[u]==Y[x0]==Y[y0]:continue
                    Z=[0,0,0];Z[j]=u;Z[a]=x0;Z[b]=y0;rhs=Ti.get(tuple(Z),F(0))
                    W.append([w*U[a].get(x0,0)*U[b].get(y0,0) for w,*U in P]+[K(rhs.numerator)/rhs.denominator])
                S=find_witness(W,len(P),original_poles)
                if S:
                    cand,C=S;C.update(omitted_mode=j,coordinate=u);R.append(C);W0=cand if W0 is None else W0&cand
        C=dict(direction=s['direction'],curve_poles=sorted(map(str,original_poles)),number_of_inconsistent_linear_pencils=len(R),
                possible_regular_rational_parameters=None if W0 is None else sorted(map(str,W0-original_poles)),witnesses=R)
        out.append(C);print({k:v for k,v in C.items() if k!='witnesses'},'seconds',round(perf_counter()-t0,1),flush=True)
    (HERE/'abstract-triangle-rational-arc-completion-certificate.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
