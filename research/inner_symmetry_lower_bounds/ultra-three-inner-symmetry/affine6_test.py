#!/usr/bin/env python3
"""Explicit 22-term AGL(1,3)-invariant MM(2,6,2) over Q[z]/(z²+z+1)."""
import itertools, json, collections, argparse
ZERO=(0,0);ONE=(1,0);Z=(0,1);ZZ=(-1,-1)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def scale(x,c):return (c*x[0],c*x[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def conj(x):a,b=x;return (a-b,-b)
def dot(a,b):
    s=ZERO
    for x,y in zip(a,b):s=add(s,mul(x,y))
    return s
G=list(itertools.product((1,2),range(3)))
def prod(g,h):c,d=g;a,b=h;return (c*a%3,(c*b+d)%3)
def build():
    # Columns may be read as: two characters, then (lambda,t)=(1,1),(1,2),(2,1),(2,2).
    Q=[]
    for a,b in G:
        Q.append([ONE,(1 if a==1 else -1,0)]+
                 [([ONE,Z,ZZ][lam*b%3] if a*lam%3==t else ZERO) for lam in (1,2) for t in (1,2)])
    T=[[scale(conj(Q[j][i]),1 if i<2 else 2) for j in range(6)] for i in range(6)] # six times Q^{-1}
    for i in range(6):
        for j in range(6):
            assert dot(Q[i],[T[k][j] for k in range(6)])==((6 if i==j else 0),0)
    out=[]
    def term(indices,X,Y,W):
        k=len(indices)
        u=[dot([(X[i*k+l],0) for l in range(k)],[Q[j][s] for s in indices]) for i in range(2) for j in range(6)]
        v=[dot([(Y[l*2+r],0) for l in range(k)],[T[s][j] for s in indices]) for j in range(6) for r in range(2)]
        out.append((tuple(u),tuple(v),tuple((w,0) for w in W)))
    for s in range(2):
        for i,k in itertools.product(range(2),repeat=2):
            term([s],[int(x==i) for x in range(2)],[int(x==k) for x in range(2)],[int((x,y)==(i,k)) for x,y in itertools.product(range(2),repeat=2)])
    # Rank-7 Strassen formulas in row-major order; W uses ordinary 2x2 output order.
    strassen=[
        ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
        ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
        ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
        ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
        ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
        ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
        ((0,1,0,-1),(0,0,1,1),(1,0,0,0))]
    for inds in ((2,3),(4,5)):
        for X,Y,W in strassen:term(inds,X,Y,W)
    return out
def full(t):
    x,y,z=t
    return tuple(mul(mul(a,b),c) for a in x for b in y for c in z)
def check():
    T=build();S=collections.Counter(map(full,T));assert len(T)==len(S)==22
    B=list(S.elements())
    equations=0
    for a,b,c in itertools.product(range(12),range(12),range(4)):
        i,j=divmod(a,6);l,k=divmod(b,2)
        ix=(a*12+b)*4+c
        tot=tuple(sum(x[ix][h] for x in B) for h in range(2))
        assert tot==((6 if (j==l and c==2*i+k) else 0),0);equations+=1
    orbits={x:set() for x in B};mats=[]
    for g in G:
        perm=[G.index(prod(g,h)) for h in G]
        imgs=[]
        for t in T:
            x,y,z=t
            trans=(tuple(x[6*i+perm[j]] for i in range(2) for j in range(6)),tuple(y[2*perm[j]+i] for j in range(6) for i in range(2)),z)
            v=full(trans);imgs.append(v);orbits[full(t)].add(v)
        assert collections.Counter(imgs)==S
        mats.append(dict(element=g,permutation=perm,fixed_terms=sum(full(t)==z for t,z in zip(T,imgs))))
    groups={frozenset(x) for x in orbits.values()};assert sum(map(len,groups))==22
    return dict(shape=[2,6,2],products=22,ring='Q[z]/(z^2+z+1); coefficient vectors encode a+b*z; divide by 6 after output',equations=equations,weighted_symmetries=mats,term_orbit_lengths=sorted(map(len,groups)))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');a=p.parse_args()
    print(json.dumps(dict(metadata=check(),factors=build()) if a.factors else check(),indent=2))
