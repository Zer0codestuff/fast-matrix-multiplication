"""Exact finite falsification checks for C881 (not the general proof)."""
from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache

def atoms(dims):
    a,b,c=dims
    D=[]
    for x,y,z in product(*(range(1,1<<n) for n in dims)):
        v=0
        for i,j,k in product(range(a),range(b),range(c)):
            if (x>>i)&(y>>j)&(z>>k)&1:
                v^=1<<((i*b+j)*c+k)
        D.append(((x,y,z),v))
    return D

def check_packet(dims,core):
    D=atoms(dims)
    tab=dict(D)
    small=atoms(tuple(d-1 for d in dims))
    t=0
    for v in core:t^=tab[v]
    tsmall=0
    ts=dict(small)
    for v in core:tsmall^=ts[v]
    assert all(tsmall!=tab0 for _,tab0 in small) or len(core)==1
    if len(core)==3:
        assert all(v^w!=tsmall for (_,v),(_,w) in combinations(small,2))
    exp=tuple(1<<(d-1) for d in dims)
    t^=tab[exp]
    expid=next(i for i,(v,_) in enumerate(D) if v==exp)
    hashes={v:i for i,(_,v) in enumerate(D)}
    n=0
    if len(core)==2:
        for i,j in combinations(range(len(D)),2):
            k=hashes.get(t^D[i][1]^D[j][1],-1)
            if j<k:
                assert expid in (i,j,k);n+=1
    elif len(core)==3:
        pairs=defaultdict(list)
        for i,j in combinations(range(len(D)),2):
            pairs[D[i][1]^D[j][1]].append((i,j))
        for i,j in combinations(range(len(D)),2):
            for k,l in pairs.get(t^D[i][1]^D[j][1],()):
                if j<k:
                    assert expid in (i,j,k,l);n+=1
    assert n
    print("tensor",dims,"core rank",len(core),"minimal decompositions with exact external atom",n)

check_packet((2,3,3),[(1,1,1),(1,2,2)])
check_packet((3,3,3),[(2,1,1),(1,2,1),(1,1,2)])

bits=7
pats=[sum(1<<j for j in w) for k in (1,2) for w in combinations(range(bits),k)]
code=[sum(1<<i for i,m in enumerate(pats) if x&m==m) for x in range(1,1<<bits)]
one=set(code); two=set()
assert len(one)==127 and 0 not in one
for a,b in combinations(code,2):
    v=a^b
    assert v not in one and v not in two
    two.add(v)
print("quadratic Boolean guard: 127 rays, all 8001 pair sums distinct, 4-wise independence exact")

for L in range(2,10):
    masks=[(1<<i)-1 for i in range(L+1)]
    for v in range(1<<L):
        legal=all(not ((v>>i)&1==0 and (v>>(i+1))&1) for i in range(L-1))
        assert legal==(v in masks)
    for n in range(L):
        assert (masks[n]^masks[n+1]).bit_count()==1
print("exact monotone wire states verified for lengths 2..9")

def cycle_legal(mask,L):
    return all(((mask>>i)&1) or not((mask>>((i+1)%L))&1) for i in range(L))
for L in range(3,9):
    # With one inward required at every vertex, the two directed cycles are
    # the only legal states. They form a simultaneous but not sequential flip.
    sols=[s for s in range(1<<L) if cycle_legal(s,L)]
    assert sols==[0,(1<<L)-1] and (sols[0]^sols[1]).bit_count()==L
print("sharp girth counterexample for L=3..8: directed cycles reverse only as a full batch")
