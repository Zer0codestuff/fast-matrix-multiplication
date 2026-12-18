#!/usr/bin/env python3
"""Exact four matrix-pencil eigenspaces and linear common-core system."""
from residual_curve_C_plane_obstruction import *
from fractions import Fraction as F
def sm(a,b):return {8*i+j:x*y for i,x in enumerate(a) if x for j,y in enumerate(b) if y}
def setup(name):
    D0,T,V=load(name)
    G=[GROUPS[0]+GROUPS[3],GROUPS[1]+GROUPS[2]]
    Ws=[integral_coords([T[i][2] for i in K]) for K in G]
    L=[];projs=[]
    for j,I in enumerate(G):
        n,U,E=Ws[1-j];assert n==6
        H=defaultdict(list)
        for i in I:
            v=[F(sum(a*b for a,b in zip(u,T[i][2]))) for u in U[n:]]
            t=next(x for x in v if x)
            H[tuple(x/t for x in v)].append((i,t))
        assert len(H)==2 and all(len(I)==4 for I in H.values())
        for h,I in sorted(H.items()):
            L.append((j,h,I))
            projs.append([i for i,t in I])
    X=[]
    for _,_,I in L:
        A=[T[i][0] for i,t in I]
        B=[[t*x for x in T[i][1]] for i,t in I]
        X.extend(sm(a,b) for a,b in itertools.product(A,B))
    P,K=elim(X,keep=True)
    print('matrix span rank',len(P),'nullity',len(K),'eigenblocks',projs,flush=True)
    for k in K:print('overlap kernel',emit(k),flush=True)
    return D0,T,G,Ws,L,X,P,K
if __name__=='__main__':setup(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
