#!/usr/bin/env python3
"""C independent graph/tiling check; assignment is for connectivity, not the random envelope."""
from itertools import product
from random import Random

def mul(a,b):
    v=0
    while b:
        if b&1: v^=a
        a<<=1
        if a&8:a^=0b1011
        b>>=1
    return v

Q=8; D=3; G=7  # Non-power of two sheets test the cover mechanism (not theorem sizes).
pc=lambda x:x&1
z=2
iz=next(i for i in range(1,Q) if mul(i,z)==1)
walk_a=[0,1,1^iz]; walk_x=[0,1,z]
keys_a={a>>1 for a in walk_a};keys_x={x>>1 for x in walk_x}
i_star=next(i for i in range(4) if i not in keys_a)
j_star=next(j for j in range(4) if j not in keys_x)
first_key=(walk_a[0],walk_x[0],0)
def rside(a,b,h,k,x):
    return (x,b^pc(mul(a,x)),
            (h+int((a>>1,x>>1)==(i_star,j_star)))%G,
            (k+int((a,x,b)==first_key))%D)

L=list(product(range(Q),range(2),range(G),range(D)))
adj=[{},{}]
tiles={}
for a,b,h,k in L:
    for x in range(Q):
        R=rside(a,b,h,k,x); _,c,H,K=R
        v=(a,b,h,k)
        adj[0].setdefault(v,[]).append(R)
        adj[1].setdefault(R,[]).append(v)
        a0=a&~1; x0=x&~1; al=a&1; xi=x&1
        b0=b^pc(mul(al,x0))
        c0=c^pc(mul(a0,x0)^mul(a0,xi))
        assert c0==b0^mul(al,xi)
        tiles.setdefault((a0,x0),{}).setdefault((al,xi,b0,k),set()).add((h,H,K))
for tile in tiles.values():
    for vals in tile.values():
        assert len({K for h,H,K in vals})==1 and len(vals)==G
assert len(adj[0])==len(adj[1])==16*D*G
assert all(len(e)==Q and len(set(e))==Q for block in adj for e in block.values())
seen=[{L[0]},set()]
todo=[(0,L[0])]
for side,v in todo:
    for w in adj[side][v]:
        if w not in seen[1-side]:
            seen[1-side].add(w);todo.append((1-side,w))
assert len(todo)==2*len(L)

# Project physical rectangles to quotient tag vertices, and compare the edge counts.
def base(v):
    return (v[0],v[1],v[3])
u={(base(l),base(r)) for l,p in adj[0].items() for r in p}
rng=Random(31129)
for _ in range(250):
    A=set(rng.sample(L,rng.randrange(len(L)+1)))
    B=set(rng.sample(L,rng.randrange(len(L)+1)))
    AA={};BB={}
    for S,F in [(A,AA),(B,BB)]:
        for x in S: F[base(x)]=F.get(base(x),0)+1
    e_sum=sum(min(AA.get(a,0),BB.get(b,0)) for a,b in u)
    E=sum(r in B for l in A for r in adj[0][l])
    assert E<=e_sum
print('PASS',len(L)*Q,'edges',len(todo),'vertices',len(tiles),'macro pairs',250,'rectangle tests')
