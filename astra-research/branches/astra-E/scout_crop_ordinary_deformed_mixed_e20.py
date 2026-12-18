"""Look for new losses after fixed-coordinate crop of the exact mixed edge family."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read,norm,normalize
from replay_global_pair_kernel import remaining
from solve_E20_four_parameter_edge_family import linear_solve
from scout_E20_eight_parameter_single_collisions import candidate
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();d=27;s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=set(s['ids']);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f);G={i:read(L0) for i,L0 in enumerate(f) if i in I}
    D=[d for d in s['directions']];R=remaining(d);pnum=len(D);out=[];zero=(F(0),)*pnum
    def crop(U,j,k,x):
        a,b=j,(j+1)%3
        if k not in (a,b):return U
        if k==a:return {i:v for i,v in U.items() if i//shape[b]!=x}
        return {i:v for i,v in U.items() if i%shape[b]!=x}
    def canonical(V,P):
        Q=defaultdict(F,V)
        for k,r in P.items():
            for i,x in r.items():Q[i]+=x
        if not any(Q.values()):return None
        w,U=normalize({i:v for i,v in Q.items() if v});W,s=norm(U)
        return w*s,W
    def state(A,x):
        C=[]
        for i,E in A.items():
            w=G[i][0];B=[]
            for U,P in E:
                V=canonical(U,{j:{i:a*x[j] for i,a in q.items()} for j,q in P.items() if x[j]})
                if V is None:break
                u,F0=V;w*=u;B.append(F0)
            if len(B)==3:C.append((i,w,tuple(B)))
        return C
    def reduce(C):
        X=list(C)
        while True:
            n0=len(X)
            for j in range(3):
                a,b=(j+1)%3,(j+2)%3;D0={}
                for i,w,V in X:
                    t=V[a],V[b]
                    if t not in D0:D0[t]=(i,defaultdict(F))
                    _,Y=D0[t]
                    for k,u in V[j]:Y[k]+=w*u
                H=[]
                for (u,v),(i,Y) in D0.items():
                    Y={i:x for i,x in Y.items() if x}
                    if not Y:continue
                    Z=[(),(),()];Z[a]=u;Z[b]=v;q,F0=normalize(Y);Z[j]=tuple(F0);H.append((i,q,tuple(Z)))
                X=H
            if len(X)==n0:return X
    def guesses(A,base):
        opt={zero};causes=defaultdict(list);N=Counter()
        for i,E in A.items():
            for j,(U,P) in enumerate(E):
                if not P or not U:continue
                V=sorted(set(U)|set().union(*(q.keys() for q in P.values())))
                for x in linear_solve([[*(P[p].get(k,0) if p in P else 0 for p in range(pnum)),-U.get(k,0)] for k in V],pnum,[]):
                    t=tuple(x);opt.add(t);causes[t].append(('zero',i,j))
        def compare(C):
            L=[];P=[]
            for (X,V),(Y,W) in C:
                if not (X or V) or not (Y or W):return []
                if not (V or W):
                    if norm(tuple(sorted(X.items())))[0]!=norm(tuple(sorted(Y.items())))[0]:return []
                elif V and W:L.append((X,V,Y,W))
                else:P.append((X,V,Y,W))
            if L:
                assert len(L)==1 and not P
                X,V,Y,W=L[0];N['joint']+=1
                return candidate(X,V,Y,W,pnum)
            if not P:return []
            Q=[]
            for r,(X,V,Y,W) in enumerate(P):
                if not V:X,Y=Y,X;V,W=W,V
                E=sorted(set(X)|set(Y)|set().union(*(v.keys() for v in V.values())))
                for k in E:Q.append([*(V[i].get(k,0) if i in V else 0 for i in range(pnum)),*(-Y.get(k,0) if r==z else 0 for z in range(len(P))),-X.get(k,0)])
            N['linear']+=1
            return [x[:pnum] for x in linear_solve(Q,pnum+len(P),list(range(pnum,pnum+len(P))))]
        for i,h in combinations(sorted(I),2):
            for j,k in combinations(range(3),2):
                P0=[(A[i][q],A[h][q]) for q in (j,k)]
                if not any(V for W0 in P0 for U,V in W0):continue
                for X in compare(P0):
                    t=tuple(X);opt.add(t);causes[t].append(('merge',i,h,j,k))
        for x in sorted(opt): 
            T=reduce(state(A,x));v=len(T)
            if v<base:
                print('GAIN',base,v,'parameters',x,'causes',causes[x],flush=True)
                yield dict(rank=v,parameters=list(map(str,x)),causes=causes[x])
        return N
    for k in range(3):
        for x,a in enumerate(R[k]):
            if a%d not in (5,7):continue
            A={i:[(crop(dict(U),j,k,x),{}) for j,U in enumerate(V)] for i,(w,V) in G.items()}
            for p,E in enumerate(D):
                for i,j,H in E:
                    X=crop({u:F(v) for u,v in H},j,k,x)
                    if X:A[i][j][1][p]=X
            old=len(reduce(state(A,zero)));hits=list(guesses(A,old))
            z=dict(axis=k,old_coord=a,idx=x,base_rank=old,hits=hits);out.append(z)
            print(z,'sec',round(perf_counter()-t0,1),flush=True)
            (HERE/'d27-E20-cropped-ordinary-8-parameter-mixed-edge-tests.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
