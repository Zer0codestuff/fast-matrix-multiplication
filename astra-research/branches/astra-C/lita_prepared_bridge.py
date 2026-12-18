"""One preparatory gauge contact followed by the exact triangular bridge."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,sys
import numpy as np
from lita_triangle_bridge import null,L,mk,gauge,try_bridge,tensor
from lita_exact_block_rank import read,write,dense,chart,BASE,OLD
from lita_pencil4 import wedge,project,p

def choices(N):
    return N+[[x+t*y for x,y in zip(a,b)] for a,b in combinations(N,2) for t in (1,2,3)]

def prep_defs(K,ax):
    fixed=dense(K[0][1+ax]);A=[dense(t[1]) for t in K]
    other=[{i:x*t[0] for i,x in dense(t[3 if ax==1 else 2]).items()} for t in K]
    return fixed,A,other

def make(G,H,b,K,sharing):
    F0,C0,W=prep_defs(K,sharing);X=[dense(G[0][1]),dense(H[0][1])]
    for N in choices(null(C0+X)):
        u=N[:2];v=N[2:];
        if not (all(v) and any(u)):continue
        # All coefficients refer to the unnormalized sparse originals.
        trial=[]
        if sharing==1:
            if len(chart([b,F0])[0])==1:
                j=next(i for i,x in enumerate(u) if x);w=[F(0)]*2;w[j]=1/u[j];trial.append(w)
            else:
                C=[dense(t[3]) for t in G+H]
                for W0 in choices(null(W+C)):
                    w=W0[:2];scale=sum(x*y for x,y in zip(u,w))
                    if scale:trial.append([c/scale for c in w])
        else:
            B1,C1=chart(W+[b]);
            if len(B1)==2:
                # w solves b=L(W,w) using the raw two overlapping forms.
                a=C1[2].get(1,F(0))/C1[1][1];z=(C1[2].get(0,F(0))-a*C1[1].get(0,F(0)))/C1[0][0]
                w=[z,a];assert L(W,w)==b
                scale=sum(x*y for x,y in zip(u,w))
                if scale:trial.append([c/scale for c in w])
            C=[dense(t[3]) for t in G+H]
            if len(chart(C+[F0])[0])==len(chart(C)[0]):
                j=next(i for i,x in enumerate(u) if x);w=[F(0)]*2;w[j]=1/u[j];trial.append(w)
        seen=set()
        for w in trial:
            if tuple(w) in seen:continue
            seen.add(tuple(w));aa,rr,other=gauge(F0,C0,W,u,w)
            if sharing==1:
                new=mk(aa,F0,rr);other=(other[0],other[2],other[1],other[3])
            else:
                new=mk(aa,rr,F0);other=(other[0],other[2],other[3],other[1])
            assert new and tensor(K)==tensor([new,other])
            res=try_bridge(G,H,[new],Counter())
            if res:
                ans=[*res,other];assert tensor(G+H+K)==tensor(ans)
                return ans

def search(f):
    dims,D=read(f);rng=np.random.default_rng(814605)
    P=[project(D,a,rng) for a in range(3)];dead=set();out=[];log=[];ct=Counter()
    for ax in range(3):
        b,c=(ax+1)%3,(ax+2)%3;order=[ax,b,c]
        X=[(r[0],*[r[z+1] for z in order]) for r in D]
        groups=[]
        for s in order:
            G=defaultdict(list)
            for i,r in enumerate(D):G[r[s+1]].append(i)
            H=[]
            for rr in G.values():
                if len(rr)<2:continue
                H.extend(combinations(rr,2))
            groups.append(H)
        if not groups[0]:continue
        for bridgeother in [1,2]:
            projA=P[ax]; projB=P[order[bridgeother]]
            if bridgeother==2:X0=[(w,a,c,b) for w,a,b,c in X]
            else:X0=X
            Q=[];A=[]
            for i,j in groups[0]:
                if X0[i][2]==X0[j][2] or X0[i][3]==X0[j][3]:continue
                z=wedge(projB,i,j)
                if z.any():Q.append([i,j]);A.append(z)
            if not Q:continue
            A=np.array(A);Ac=A[:,::-1]*[1,-1,1,1,-1,1]
            W=[];K=[]
            for sharing in [1,2]:
                mode=sharing if bridgeother==1 else 3-sharing
                for i,j in groups[mode]:
                    z=wedge(projA,i,j)
                    if z.any():K.append((i,j,sharing));W.append(z[::-1]*[1,-1,1,1,-1,1])
            if not K:continue
            W=np.array(W)
            for i,(u,v) in enumerate(Q):
                if u in dead or v in dead:continue
                J=np.flatnonzero(Ac[i+1:]@A[i]%p==0)+i+1
                for k in J:
                    l,m=Q[k]
                    if l in dead or m in dead or X0[u][1]==X0[l][1]:continue
                    G,H=[X0[u],X0[v]],[X0[l],X0[m]]
                    U=[dense(t[2]) for t in G+H];N=null(U)
                    if not N:continue
                    ct['bridges']+=1
                    z=wedge(projA,u,l);cand=np.flatnonzero(W@z%p==0)
                    for h in cand:
                        j,k,sharing=K[h]
                        if j in dead or k in dead or len({u,v,l,m,j,k})!=6:continue
                        ct['prepare_candidates']+=1
                        prep=[X0[j],X0[k]]
                        for n in N:
                            bridge=L(U[:2],n[:2]);assert bridge
                            Y=make(G,H,bridge,prep,sharing)
                            if not Y:continue
                            ids=[u,v,l,m,j,k];dead.update(ids);log.append((ax,bridgeother,sharing,ids));print(f.name,log[-1],flush=True)
                            for w,v0,v1,v2 in Y:
                                t=[None,None,None];t[ax]=v0;t[b],t[c]=(v1,v2) if bridgeother==1 else (v2,v1);out.append((w,*t))
                            break
                        else:continue
                        break
                    else:continue
                    break
    if log:
        E=[r for i,r in enumerate(D) if i not in dead]+out
        fn='x'.join(map(str,dims))+f'_m{len(E)}_prepared_bridge_Q.txt.gz';write(BASE/fn,dims,E);print(fn,flush=True)
    print(f.name,dict(ct),flush=True);return dict(file=f.name,counts=dict(ct),steps=log)

if __name__=='__main__':
    rows=[search(Path(f)) for f in sys.argv[1:]]
    with (BASE/('C-FMM-20-prepared-bridge-'+str(len(rows))+'.json')).open('x') as out:json.dump(rows,out,indent=2);out.write('\n')
