"""Sparse exact modular fibre tangent scan for complete ordinary triangle packets."""
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
import json,sys
from verify_abstract_triangle_packet_ranks import abstract
from obstruction_collision_packet_ranks import fixed_basis,P
from merge_weighted_pairs_exact import norm
HERE=Path(__file__).resolve().parent

def sparse_add(M,V):
    A=V.copy()
    while A:
        k=min(A);v=A[k]
        if k not in M:
            q=pow(v,-1,P);M[k]={j:q*u%P for j,u in A.items()};return k
        R=M[k]
        for j,u in R.items():
            w=(A.get(j,0)-v*u)%P
            if w:A[j]=w
            else:A.pop(j,None)
    return None

def run(k,filter_mode):
    t0=perf_counter();B=abstract(k);R=([list(range(4*k*(k-1)))]*3 if filter_mode else [fixed_basis(B,j)[1] for j in range(3)]);D=[{r:i for i,r in enumerate(S)} for S in R];edges=[tuple(sorted((u,v))) for b,(u,v) in product(range(4),permutations(range(k),2))]
    T=[]
    for w,V in B:
        X=[]
        for j,F0 in enumerate(V):
            U,s=norm(tuple((D[j][i],v) for i,v in F0 if i in D[j]));X.append(U);w*=s
        T.append((int(w),*X))
    dims=list(map(len,R));r=len(T);n=sum(dims);outs=[];offs=[0,dims[0],dims[0]+dims[1]]
    J=defaultdict(dict)
    for i,(w,*V) in enumerate(T):
        V0=set(w for A in V for q,h in A for w in edges[q]) if filter_mode else set()
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3
            for z in range(dims[j]):
                col=n*i+offs[j]+z;W=[0,0,0];W[j]=z
                if filter_mode and not set(edges[z])<=V0:outs.append(col)
                for (u,s),(v,t) in product(V[a],V[b]):
                    W[a]=u;W[b]=v
                    if filter_mode and len({edges[x] for x in W})<filter_mode:continue
                    p=(W[0]*dims[1]+W[1])*dims[2]+W[2]
                    J[p][col]=w*s*t%P
    print(k,'matrix',len(J),n*r,'nonzero',sum(map(len,J.values())),'sec',round(perf_counter()-t0,1),flush=True)
    M={}
    for q in sorted(J.values(),key=len):sparse_add(M,q)
    O=set(outs);print(k,'rank',len(M),'kernel',n*r-len(M),'max echelon width',max(map(len,M.values())),'outside column count/rank',len(O),len(O&set(M)),'sec',round(perf_counter()-t0,1),flush=True)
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
                    X,Y=T[i0],T[h0];w=X[0]*pow(Y[0],-1,P)%P
                    V={n*i0+offs[a]+q:x%P for q,x in Y[a+1]};V.update({n*h0+offs[b]+q:-w*x%P for q,x in X[b+1]})
                    s=sparse_add(G,V);cnt['flip_attempts']+=1;cnt['independent_flips']+=s is not None
    d=n*r-len(M);rank0=len(G);print('known',rank0,cnt,'extra',d-rank0,'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/f'abstract-bulk-{k0}-vertices-Jacobian-atleast-{filter_mode}-edge-rows.json').write_text(json.dumps(dict(vertices=k0,terms=r,shape=dims,variables=n*r,Jacobian_rows=len(J),rank_lower=len(M),known_tangent_rank=rank0,filter_mode=filter_mode,outside_columns=len(O),outside_pivots=len(O&set(M))),indent=2))
    if filter_mode:return
    # exact modular echelon directions, skip each already explained by gauges/flips.
    out=[];Q=sorted(set(range(n*r))-set(M));M0=sorted(M.items(),reverse=True)
    for j in Q:
        V={j:1}
        for k,R0 in M0:
            s=sum(v*V.get(q,0) for q,v in R0.items() if q!=k)%P
            if s:V[k]=-s%P
        if sparse_add(G,V) is not None:out.append(sorted(V.items()))
        if len(G)==d:break
    print('liftable proposals',len(out),'support lengths',[len(v) for v in out][:30],flush=True)
    (HERE/f'abstract-bulk-{k0}-vertices-Jacobian-sparse.json').write_text(json.dumps(dict(vertices=k0,terms=r,shape=dims,variables=n*r,Jacobian_rows=len(J),rank_lower=len(M),known_tangent_rank=rank0,tangent_modular_complements=out),indent=2))
if __name__=='__main__':k0=int(sys.argv[1]);run(k0,int(sys.argv[2]))
