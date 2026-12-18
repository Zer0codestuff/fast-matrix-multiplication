"""Follow projected triangle directions, then try exact off-diagonal completions."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
from time import perf_counter
from random import Random
import json
from flint import fmpq,fmpq_mat
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
from orbit_dependency_transport import recon
from obstruction_collision_packet_ranks import basis,P
from solve_mixed_tangent_paths import coefficients,clean_gauges
from solve_E20_four_parameter_edge_family import linear_solve
from merge_weighted_pairs_exact import norm
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])

def tensor(T):
    D=defaultdict(F)
    for w,*A in T:
        S=[[(i,x) for i,x in U.items() if x] for U in A]
        for (i,u),(j,v),(k,z) in product(*S):D[i,j,k]+=w*u*v*z
    return {i:x for i,x in D.items() if x}

def search(max0):
    t0=perf_counter();T0=abstract(3);X=list(product(range(4),permutations(range(3),2)));Y=[tuple(sorted(e)) for b,e in X];Q=tuple(sorted(set(Y)))
    V0={e for e in ((0,1),(1,2),(2,0))};T=[];E=[]
    for w,V in T0:
        if not all(X[i][1] in V0 for U in V for i,c in U):continue
        A=[tuple((i,c) for i,c in U if Y[i]!=Q[j]) for j,U in enumerate(V)]
        if all(A):T.append((w,A));E.append((w,*(dict(U) for U in V)))
    Ti=tensor(E);B,Tc=tangent(T,scaled=True)
    dims=B['shape'];m=sum(dims);n=max(dims)
    T1=[]
    for w,*U in Tc:
        V=[]
        for W in U:
            A=dict(W);V.append(tuple(A.get(i,0) for i in range(n)))
        T1.append((w,*V))
    V=[]
    for J in B['unlifted_proposals']:
        H={i:recon(v,P) for i,v in J};assert all(x is not None for x in H.values());A=[]
        for i,(w,*X0) in enumerate(T1):
            b0=0;U=[]
            for j in range(3):
                U.append(tuple(H.get(i*m+b0+k,F(0))/w if k<dims[j] else F(0) for k in range(n)));b0+=dims[j]
            A.append(U)
        A=clean_gauges(T1,A);r=coefficients(T1,A);V.append(A)
        print('projected hidden tangent','resid',r,'support',sum(sum(map(bool,u)) for R in A for u in R),flush=True)
    if not V:return
    # Lift projected native coordinates through the full vector spans of
    # each non-omitted factor. Scales of original restricted forms are
    # absorbed in the stored weights.
    lifts=[]
    for j,S in enumerate(B['axes']):
        A=[dict(U[j]) for w,U in T];L=[[u.get(k,0) for u in A] for k in S];J=basis(list(zip(*L)));assert len(J)==len(S);M=mat([[q[i] for i in J] for q in L]).inv()
        W=sorted(set().union(*(A[i].keys() for i in J)));G=mat([[A[i].get(k,0) for i in J] for k in W])*M
        lifts.append((W,G))
    def lift(U):
        out=[]
        for (w,*A),Z in zip(T1,U):
            R=[]
            for j,(W,M) in enumerate(lifts):
                rr=M*mat([[a+z] for a,z in zip(A[j][:dims[j]],Z[j][:dims[j]])])
                R.append({k:F(int(rr[i,0].numerator),int(rr[i,0].denominator)) for i,k in enumerate(W) if rr[i,0]})
            out.append((w,*R))
        return out
    def completion(P):
        O=[sorted({i for i in range(len(X)) if X[i][1] in V0 and Y[i]==Q[j]}) for j in range(3)]
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3;A=sorted({i for i in range(len(X)) if X[i][1] in V0 and i not in O[a]});B=sorted({i for i in range(len(X)) if X[i][1] in V0 and i not in O[b]})
            for u in O[j]:
                W=[]
                for x,y in product(A,B):
                    if Y[u]==Y[x]==Y[y]:continue
                    Z=[0,0,0];Z[j]=u;Z[a]=x;Z[b]=y
                    W.append([w*U[a].get(x,0)*U[b].get(y,0) for w,*U in P]+[Ti.get(tuple(Z),0)])
                S=linear_solve(W,len(P),[])
                if not S:return False
                for V,c in zip(P,S[0]):V[j+1][u]=c
        Z=tensor(P);C={k:v-Ti.get(k,0) for k,v in Z.items() if v!=Ti.get(k,0)}
        for k,v in Ti.items():
            if k not in Z:C[k]=-v
        return C if all(len({Y[i] for i in k})==1 for k in C) else False
    from sympy import sympify,symbols,Poly,QQ,cancel,limit,oo
    t,z=symbols('t z');data=json.load(open(HERE/'abstract-projected-triangle-higher-order-paths.json'))
    counts=Counter();out=[]
    for h in data:
        if h.get('exact_rational_residual',1):continue
        L0=[[[sympify(w) for w in A] for A in K] for K in h['rational_factors']]
        P0=set()
        for K in L0:
            for U in K:
                for v in U:
                    a,b=cancel(v).as_numer_denom()
                    P0.update(Poly(b,t,domain=QQ).ground_roots())
        for x in sorted(P0,key=str)+[oo]:
            changed=[];totals=[]
            for K in L0:
                N=[];G=[]
                for U in K:
                    V=[cancel(v.subs(t,(x+z) if x is not oo else 1/z)) for v in U]
                    deg=[]
                    for v in V:
                        if v==0:deg.append(None)
                        else:
                            a,b=v.as_numer_denom()
                            deg.append(min(a[0][0] for a in Poly(a,z).terms())-min(a[0][0] for a in Poly(b,z).terms()))
                    g=min(k for k in deg if k is not None);G.append(g)
                    N.append([limit(v*z**(-g),z,0) for v in V])
                if sum(G)>0:N[0]=[0]*len(N[0])
                totals.append(sum(G));changed.append(N)
            print('dir',h['direction'],'chart limit',x,'term valuations',totals,flush=True)
            if min(totals)<0:continue
            R=[[[F(v)-a for v,a in zip(V,A)] for V,A in zip(K,Q[1:])] for K,Q in zip(changed,T1)]
            T2=lift(R);C0=completion(T2);counts['finite projected limit']+=1
            if C0 is not False:
                counts['completed']+=1;out.append(dict(direction=h['direction'],parameter=str(x),diag_changes=[[k,str(v)] for k,v in C0.items()],terms=[[str(w),*[{i:str(a) for i,a in U.items()} for U in A0]] for w,*A0 in T2]))
                print('COMPATIBLE completion',h['direction'],x,'diagonal changes',len(C0),flush=True)
    (HERE/'abstract-triangle-rational-arc-pole-limits-completion.json').write_text(json.dumps(dict(counts=counts,successful=out),indent=2))
    print(counts,'seconds',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':search(int(__import__('sys').argv[1]))
