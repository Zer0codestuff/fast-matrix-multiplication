"""Share patched pure-A triple paths using the protected high colour balance."""
from functools import cache


def add(X,Y,s=1):return tuple(tuple(u+s*v for u,v in zip(a,b,strict=True)) for a,b in zip(X,Y,strict=True))

def orient(Z):
    w=next(u for W in Z for u in W if u);s=1 if w>0 else -1
    return tuple(tuple(s*u for u in W) for W in Z),s

def support(Z):return sum(any(v) for v in Z)

@cache
def forest(states):
    H={};R=set(states)
    while R:
        v=min(R,key=lambda Z:(support(Z),Z));R.remove(v);H[v]=None;queue=[v]
        for U in queue:
            for T in sorted(R):
                for s in (1,-1):
                    J=[j for j in range(3) if any(x!=s*y for x,y in zip(T[j],U[j]))]
                    if len(J)==1:
                        H[T]=(U,s,J[0]);R.remove(T);queue.append(T);break
    cost=sum(max(0,support(w)-1) if V is None else 1 for w,V in H.items())
    sep=sum(max(0,support(w)-1) for w in H)
    if sep<cost:return {w:None for w in H},sep
    return H,cost


def lower(leg,cycle,targets,low_vertices,pair,high=True,omit=None):
    X={}
    for i,R in targets.items():
        Z=[]
        for u,v in cycle:
            L=[R.get((u,v),{}).get(q,0) for q in range(4)]
            if high:L[2]-=L[3];L[3]=0
            if v in low_vertices:L[0]-=L[1];L[1]=0
            Z.append(tuple(L))
        X[i]=orient(tuple(Z))
    J={W for i,(W,s) in X.items() if i!=omit};H,cost=forest(tuple(sorted(J)))
    assert cost<=(6 if high else 9)
    def arc(j,Q):
        u,v=cycle[j]
        return pair(u,v,tuple((i,w) for i,w in enumerate(Q) if w)) if any(Q) else leg.zero
    @cache
    def realize(Z):
        V=H.get(Z)
        if V is None:return sum((arc(j,W) for j,W in enumerate(Z) if any(W)),leg.zero)
        X,s,j=V;Q=tuple(u-s*v for u,v in zip(Z[j],X[j]))
        return s*realize(X)+arc(j,Q)
    return {i:(s*realize(W)).x for i,(W,s) in X.items()},cost
