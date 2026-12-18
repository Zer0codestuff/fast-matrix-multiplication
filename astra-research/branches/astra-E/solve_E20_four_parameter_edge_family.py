"""Exact zeros and proportional pairs on the four-dimensional physical edge family."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read,norm,normalize
from solve_mixed_edge_plane_collisions import rational_points,wedge
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def linear_solve(A,n,wanted):
    M={};rhs={}
    for R0 in A:
        V=list(map(F,R0))
        for k,r in sorted(M.items()):
            q=V[k]
            if q:V=[x-q*y for x,y in zip(V,r)]
        h=next((k for k,x in enumerate(V[:n]) if x),None)
        if h is None:
            if V[-1]:return []
            continue
        x=V[h];M[h]=[u/x for u in V]
    idx=sorted(set(range(n))-set(M));res=[]
    S=[(0,)*len(idx)]+[tuple(x**j for j in range(len(idx))) for x in range(1,len(idx)+4)]
    for p in S:
        X=[F(0)]*n
        for i,v in zip(idx,p):X[i]=F(v)
        for k,R in sorted(M.items(),reverse=True):X[k]=R[-1]-sum(r*x for r,x in zip(R[k+1:n],X[k+1:]))
        if all(X[j] for j in wanted):res.append(X);break
    return res

def search():
    t0=perf_counter();s=json.load(open(HERE/'d27-E20-two-anchor-edge-exact-family.json'));I=set(s['ids']);G={}
    with gzip.open(HERE/(s['source']),'rt') as f:
        load(f)
        for i,L0 in enumerate(f):
            if i in I:G[i]=read(L0)
    A={i:[(dict(U),{}) for U in V] for i,(w,V) in G.items()}
    for p,D in enumerate(s['directions']):
        for i,j,H in D:A[i][j][1][p]={k:F(q) for k,q in H}
    idx=list(range(4));detect=set();D0=[];N=Counter()
    def const(a,b):
        x=tuple(a.items());y=tuple(b.items())
        return norm(x)[0]==norm(y)[0]
    def zero(X):
        B,H=X
        if not H:return []
        E=sorted(set(B)|set().union(*(v.keys() for v in H.values())))
        return linear_solve([[(H[i].get(k,0) if i in H else 0) for i in idx]+[-B.get(k,0)] for k in E],4,[])
    for i,R in A.items():
        for j,X in enumerate(R):
            S=zero(X)
            for x in S:detect.add(tuple(x));D0.append(('zero',i,j,list(map(str,x))))
    def compare(i,h,j,k):
        C=[(A[i][q],A[h][q]) for q in (j,k)];L=[];P=[]
        for (X,V),(Y,W) in C:
            if not (V or W):
                if not const(X,Y):return
            elif V and W:L.append((X,V,Y,W))
            else:P.append((X,V,Y,W))
        if not L:
            if not P:return
            Q=[]
            for r,(X,V,Y,W) in enumerate(P):
                if not V:X,Y=Y,X;V,W=W,V
                E=sorted(set(X)|set(Y)|set().union(*(v.keys() for v in V.values())))
                for k in E:Q.append([*(V[i].get(k,0) if i in V else 0 for i in idx),*(-Y.get(k,0) if r==z else 0 for z in range(len(P))),-X.get(k,0)])
            for x in linear_solve(Q,4+len(P),list(range(4,4+len(P)))):yield tuple(x[:4])
            N['linear']+=1
        else:
            assert len(L)==1 and not P,(C,L,P)
            X,V,Y,W=L[0]
            N['joint']+=1
            if V.keys().isdisjoint(W.keys()):
                # Linearize u=lambda*beta independently for the second
                # factor. Select lambda nonzero and recover beta exactly.
                v=list(V);w=list(W);n=len(v)+len(w)
                E=sorted(set(X)|set(Y)|set().union(*(u.keys() for u in (*V.values(),*W.values()))))
                Q=[[*[V[i].get(k,0) for i in v],*[-W[i].get(k,0) for i in w],-Y.get(k,0),-X.get(k,0)] for k in E]
                for x in linear_solve(Q,n+1,[n]):
                    z=[F(0)]*4
                    for i,t in zip(v,x):z[i]=t
                    for i,t in zip(w,x[len(v):]):z[i]=t/x[n]
                    yield tuple(z)
            else:
                h=sorted(set(V)|set(W));assert len(h)<=2
                E=sorted(set(X)|set(Y)|set().union(*(u.keys() for u in (*V.values(),*W.values()))))
                R=[]
                for B,A0 in ((X,V),(Y,W)):
                    S=[[B.get(k,0)]+[A0[i].get(k,0) if i in A0 else 0 for i in h] for k in E]
                    if len(h)==1:S=[t+[0] for t in S]
                    R.append(S)
                Q=wedge(*R)
                for x in rational_points(Q):
                    z=[F(0)]*4
                    for i,t in zip(h,x):z[i]=t
                    yield tuple(z)
    for i,h in combinations(sorted(I),2):
        for j,k in combinations(range(3),2):
            for x in compare(i,h,j,k) or ():
                detect.add(x);D0.append(('merge',i,h,j,k,list(map(str,x))))
    print('rank-changing candidates',len(detect),'equation cases',N,'seconds',round(perf_counter()-t0,1),flush=True)
    records=[]
    for p in sorted(detect):
        Q=[]
        for i,(w,V) in G.items():
            W0=[]
            for j,(Y,U) in enumerate(A[i]):
                F0=defaultdict(F,Y)
                for t,q in U.items():
                    for k,v in q.items():F0[k]+=p[t]*v
                F0={k:q for k,q in F0.items() if q}
                if not F0:break
                u,F1=normalize(F0);w*=u;W0.append(F1)
            if len(W0)==3:Q.append((i,w,W0))
        k0=len(Q)
        for a,b in combinations(range(3),2):
            D=defaultdict(list)
            for i,w,V in Q:D[(norm(V[a])[0],norm(V[b])[0])].append(i)
            k0=min(k0,len(D))
        assert k0<56,(p,k0)
        records.append(dict(parameters=list(map(str,p)),rank_upper=k0,terms=[(i,str(w),V) for i,w,V in Q]))
    (HERE/'d27-E20-four-parameter-edge-family-drop-tests.json').write_text(json.dumps(dict(records=records,certificates=D0,tests=N),indent=2))
    print('exact candidates passed',len(records),'secs',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':search()
