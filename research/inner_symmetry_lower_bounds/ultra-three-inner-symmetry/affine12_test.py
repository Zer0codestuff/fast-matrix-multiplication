#!/usr/bin/env python3
"""All-integer pre-normalization certificate: MM(2,12,2), 45 terms, AGL(1,4)-equivariant."""
import itertools,collections,json,argparse
def times(x,y):
    # F4 used only to label permutations; coefficient arithmetic is in Z.
    w=0
    while y:
        if y&1:w^=x
        x<<=1
        if x&4:x^=7
        y>>=1
    return w
def tr(x):return x^times(x,x)
def build():
    units=(1,2,3);G=list(itertools.product(units,range(4)))
    Q=[[int(a==s) for s in units]+
       [((1-2*tr(times(l,b))) if times(a,l)==t else 0) for l in units for t in units] for a,b in G]
    assert all(x in (-1,0,1) for row in Q for x in row)
    # Q Q^T=4 I.
    assert [[sum(z*w for z,w in zip(x,y)) for y in Q] for x in Q]==[[4*int(i==j) for j in range(12)] for i in range(12)]
    out=[]
    def term(ix,x,y,z):
        b=len(ix)
        u=tuple(sum(x[i*b+k]*Q[j][s] for k,s in enumerate(ix)) for i in range(2) for j in range(12))
        v=tuple(sum(y[2*k+i]*Q[j][s] for k,s in enumerate(ix)) for j in range(12) for i in range(2))
        out.append((u,v,tuple(z)))
    def outer(ix):
        for i,k in itertools.product(range(2),repeat=2):
            term([ix],[int(j==i) for j in range(2)],[int(j==k) for j in range(2)],[int(j==2*i+k) for j in range(4)])
    st7=[
        ((1,0,0,1),(1,0,0,1),(1,0,0,1)),((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
        ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
        ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
        ((0,1,0,-1),(0,0,1,1),(1,0,0,0))]
    for j in range(3):outer(j)
    for j in (3,6,9):
        for x,y,z in st7:term([j,j+1],x,y,z)
        outer(j+2)
    return G,out
def signature(t):
    x,y,z=t
    # Exactly normalize real signed factors; all are ternary.
    a=next(v for v in x if v);b=next(v for v in y if v)
    assert a in (-1,1) and b in (-1,1)
    return (tuple(t*a for t in x),tuple(t*b for t in y),tuple(t*a*b for t in z))
def check():
    G,ts=build();S=collections.Counter(map(signature,ts));assert len(S)==len(ts)==45
    eq=0
    for i,j,z in itertools.product(range(24),range(24),range(4)):
        s=sum(x[i]*y[j]*w[z] for x,y,w in ts);r,a=divmod(i,12);b,k=divmod(j,2)
        assert s==4*int(a==b and z==2*r+k);eq+=1
    act=[]
    for c,d in G:
        per=[G.index((times(c,a),times(c,b)^d)) for a,b in G]
        trans=[(tuple(x[12*i+per[j]] for i in range(2) for j in range(12)),
                tuple(y[2*per[j]+i] for j in range(12) for i in range(2)),z) for x,y,z in ts]
        assert collections.Counter(map(signature,trans))==S
        act.append(dict(element=(c,d),permutation=per,fixed=sum(signature(a)==signature(b) for a,b in zip(ts,trans))))
    return dict(shape=[2,12,2],products=45,common_denominator=4,equations=eq,max_factor_entry=max(abs(x) for t in ts for f in t for x in f),symmetries=act)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');a=p.parse_args()
    print(json.dumps(dict(metadata=check(),factors=build()[1]) if a.factors else check(),indent=2))
