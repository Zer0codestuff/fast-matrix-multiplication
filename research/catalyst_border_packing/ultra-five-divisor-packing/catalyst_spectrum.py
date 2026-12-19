#!/usr/bin/env python3
"""Replay moment/profile identities and a minimal mixed-aspect exact catalyst."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb
import json

S=((1,16,16),(1,20,5))
T=((4,1,2),(12,2,1),(1,8,1))
C=((1,1,1),(1,1,2))
E=((0,0,0,8,0,0),(4,4,0,4,0,0),(0,0,2,0,1,1),(0,0,10,0,0,0))


def mu(P):
    x=Counter()
    for a,b,c in P:x[F(b,c)]+=a*c
    return x


def kr(A,B):return [tuple(x*y for x,y in zip(s,t))for s,t in product(A,B)]


def differ(A,B):
    X=mu(A);Y=mu(B)
    return {r:Y[r]-X[r]for r in X.keys()|Y.keys()}


def stops(D):
    return {r:sum(w*max(F(0),x-r)for x,w in D.items())for r in sorted(D)}


def factors(T,C,E0):
    # Literal factorized trace, preserving all independent target labels.
    X=kr(S,C);Y=kr(T,C)
    count=[0]*len(Y);got=Counter()
    for (a,b,c),row in zip(X,E0):
        U=[];V=[]
        for j,((ur,vr,wr),n) in enumerate(zip(Y,row)):
            for h in range(n):
                base=count[j];count[j]+=a
                U.extend((j,base,k)for k in range(vr))
                V.extend((j,base,l)for l in range(wr))
        assert (len(U),len(V))==(b,c)
        for (j,h,k),(jj,hh,l),m in product(U,V,range(a)):
            if (j,h)!=(jj,hh):continue
            t,g=divmod(j,len(C));ag,vg,wg=C[g]
            i,ig=divmod(h+m,ag);k0,k1=divmod(k,vg);l0,l1=divmod(l,wg)
            got[(((t,i,k0),(g,ig,k1)),((t,k0,l0),(g,k1,l1)),((t,l0,i),(g,l1,ig)))]+=1
    assert count==[a for a,b,c in Y]
    want=Counter()
    for (t,(a,b,c)),(g,(e,f,h)) in product(enumerate(T),enumerate(C)):
        for i,j,k,x,y,z in product(range(a),range(b),range(c),range(e),range(f),range(h)):
            want[(((t,i,j),(g,x,y)),((t,j,k),(g,y,z)),((t,k,i),(g,z,x)))]+=1
    assert got==want and max(got.values())==1
    return len(want)


def layers(u,v,lo=(1,1)):
    if u==v==0:yield ()
    for i,j in product(range(1,u+1),range(1,v+1)):
        if (i,j)>=lo:
            for tail in layers(u-i,v-j,(i,j)):yield ((i,j),)+tail


def poly_tests():
    ans=[]
    for t in (F(1),F(3,2),F(19,10),F(199,100)):
        for n in range(1000):
            cb=lambda j:comb(n,j)if 0<=j<=n else 0
            values=[cb(k)-t*cb(k-1)+cb(k-2)for k in range(n+3)]
            if min(values)>=0:
                ans.append((str(t),n))
                break
        else:raise AssertionError(t)
    return ans


def run():
    D=differ(S,T)
    assert sum(D.values())==sum(r*w for r,w in D.items())==0
    assert stops(D)=={F(1,2):0,F(1):4,F(2):-4,F(4):4,F(8):0}
    assert min(stops(differ(kr(S,C),kr(T,C))).values())>=0
    candidates=[]
    for z in range(2,6):
        for u in range(1,z):
            v=z-u
            for prof in layers(u,v):
                P=tuple((1,i,j)for i,j in prof)
                ok=min(stops(differ(kr(S,P),kr(T,P))).values())>=0
                candidates.append(dict(u=u,v=v,profile=prof,passes=ok))
    assert [(x["u"],x["v"],x["profile"])for x in candidates if x["passes"]]==[(2,3,((1,1),(1,2)))]
    for x in (F(1,7),F(1,2),F(1),F(7,3),F(7)):
        lhs=sum(w*(2*x)**i for i,w in zip(range(-1,4),(8,-16,12,-5,1)))
        assert lhs==4*(x-1)*(2*x-1)/x*(1-x+x*x)
    return dict(source=S,target=T,catalyst=C,transport=E,source_outside=[36,21],
                base_stop_loss={str(r):str(d)for r,d in stops(D).items()},
                exact_factorized_trace_terms=factors(T,C,E),tiny_catalyst_profiles=candidates,
                polynomial_multiplier_by_parameter=poly_tests())
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
