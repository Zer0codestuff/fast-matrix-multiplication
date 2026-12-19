#!/usr/bin/env python3
"""Independent dense finite-field checks for centroid monoidality."""
from itertools import product
from random import Random
import json
from slack import rr


def local_end(T,D,modes,p):
    starts={}
    N=0
    for q in modes:
        starts[q]=N;N+=D[q]**2
    labels=list(product(*(range(d)for d in D)))
    ids={s:i for i,s in enumerate(labels)}
    out=[[0]*N for _ in range((len(modes)-1)*len(labels))]
    r0=modes[0]
    for s,x in T:
        for i,q in enumerate(modes[1:]):
            for h,sign in ((r0,1),(q,-1)):
                for j in range(D[h]):
                    t=s[:h]+(j,)+s[h+1:]
                    r=i*len(labels)+ids[t];c=starts[h]+j*D[h]+s[h]
                    out[r][c]=(out[r][c]+sign*x)%p
    return N-len(rr(out,N,p)[1])


def concise(T,D,p):
    for q,n in enumerate(D):
        W=list(product(*(d for i,d in enumerate([range(d)for d in D])if i!=q)))
        pos={x:i for i,x in enumerate(W)}
        A=[[0]*len(W)for _ in range(n)]
        for t,x in T:A[t[q]][pos[t[:q]+t[q+1:]]]=x
        if len(rr(A,len(W),p)[1])!=n:return False
    return True


def random_tensor(D,p,R):
    while True:
        T=[(s,R.randrange(p))for s in product(*(range(d)for d in D))]
        T=[(s,x)for s,x in T if x]
        if concise(T,D,p):return T


def tensor(A,D,B,E,p):
    return [(tuple(x*w+y for x,y,w in zip(a,b,E)),v*z%p)
            for (a,v),(b,z) in product(A,B)],tuple(x*y for x,y in zip(D,E))


def pencil(d,p):
    A=[((i,i,0),1)for i in range(d)]+[((i,i+1,1),1)for i in range(d-1)]
    D=(d,d,2)
    assert concise(A,D,p)
    dims=[local_end(A,D,l,p)for l in [(0,1),(0,2),(1,2),(0,1,2)]]
    assert dims==[d,1,1,1]
    return dims


def run():
    ms=[(0,1),(0,2),(1,2),(0,1,2)]
    out=[]
    for p,D,E,q in product((2,3,7),((2,2,2),(2,3,2)),((2,2,2),(2,2,3)),range(2)):
        R=Random(55019+p+q+sum(D)+4*sum(E))
        A=random_tensor(D,p,R);B=random_tensor(E,p,R)
        C,G=tensor(A,D,B,E,p)
        assert concise(C,G,p)
        a=[local_end(A,D,I,p)for I in ms]
        b=[local_end(B,E,I,p)for I in ms]
        c=[local_end(C,G,I,p)for I in ms]
        assert c==[x*y for x,y in zip(a,b)]
        out.append(dict(p=p,shapes=[D,E],component_dimensions=[a,b],product_dimensions=c))
    probes=[(d,p,pencil(d,p))for d,p in product(range(3,8),(2,3,7))]
    return dict(dense_checks=len(out)*4,dense_results=out,jordan_pair_radical_tests=probes)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
