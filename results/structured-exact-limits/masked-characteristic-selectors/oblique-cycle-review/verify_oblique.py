"""Exact dyadic rational rank tape using the CEG18 context graph."""
from collections import defaultdict, Counter
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction as Q
import hashlib, json, sys

# CEG, arXiv:quant-ph/9706009, equations (1)--(9). Scalars are exact.
BASIS = (
 ((0,0,0,1),(0,0,1,0),(1,1,0,0),(1,-1,0,0)),
 ((0,0,0,1),(0,1,0,0),(1,0,1,0),(1,0,-1,0)),
 ((1,-1,1,-1),(1,-1,-1,1),(1,1,0,0),(0,0,1,1)),
 ((1,-1,1,-1),(1,1,1,1),(1,0,-1,0),(0,1,0,-1)),
 ((0,0,1,0),(0,1,0,0),(1,0,0,1),(1,0,0,-1)),
 ((1,-1,-1,1),(1,1,1,1),(1,0,0,-1),(0,1,-1,0)),
 ((1,1,-1,1),(1,1,1,-1),(1,-1,0,0),(0,0,1,1)),
 ((1,1,-1,1),(-1,1,1,1),(1,0,1,0),(0,1,0,-1)),
 ((1,1,1,-1),(-1,1,1,1),(1,0,0,1),(0,1,-1,0)),
)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
occurs=defaultdict(list)
for i,B in enumerate(BASIS):
    assert all(dot(v,w)==0 for v,w in combinations(B,2))
    assert all(dot(v,v) in (1,2,4) for v in B)
    for v in B:occurs[v].append(i)
assert len(occurs)==18 and set(map(len,occurs.values()))=={2}
base={tuple(loc):v for v,loc in occurs.items()}
assert len(base)==18 and Counter(i for e in base for i in e)=={i:4 for i in range(9)}

triangles=[tuple(combinations(tri,2)) for tri in combinations(range(9),3)
           if all(e in base for e in combinations(tri,2))]
assert len(triangles)==6 and len(set(sum(triangles,())))==18
split={min(e) for e in triangles}
graph=[]
ctx=9
for (a,b),ray in sorted(base.items()):
    comp=tuple(v for v in BASIS[a] if v!=ray)
    if (a,b) not in split:graph.append((a,b,(ray,),comp))
    else:
        graph.extend(((a,ctx,(ray,),comp),(ctx,ctx+1,comp,(ray,)),(ctx+1,b,(ray,),comp)))
        ctx+=2
assert (ctx,len(graph))==(21,30)

def pi(W):
    """Two copies of the projector, placed in contiguous coordinate blocks."""
    return tuple(tuple(sum(Q(w[i%4]*w[j%4],dot(w,w)) for w in W)
        if i//4==j//4 else Q(0) for j in range(8)) for i in range(8))
I=pi(((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)))
adj=[set() for _ in range(ctx)]
for a,b,_,_ in graph:
    adj[a].add(b);adj[b].add(a)
for a in range(ctx):
    mats=[pi(W) for i,j,W,V in graph if a in (i,j)]
    assert all(sum(M[i][j] for M in mats)==I[i][j] for i,j in product(range(8),repeat=2))
assert not any(c in adj[b] and c in adj[a] and b in adj[a]
               for a,b,c in combinations(range(ctx),3))

@lru_cache(None)
def matching(S):
    if not S:return ()
    i=(S&-S).bit_length()-1
    best=matching(S^(1<<i))
    if len(best)==S.bit_count()//2:return best
    for j in sorted(adj[i]):
        if (S>>j)&1:
            Q0=((i,j),)+matching(S^(1<<i)^(1<<j))
            if len(Q0)>len(best):best=Q0
            if len(best)==S.bit_count()//2:break
    return best
mat=matching((1<<ctx)-1)
assert len(mat)==10

# Load the independent, verified local C6 tape. The import also runs
# its fixed replay, captured silently; no workspace output is needed.
import contextlib, importlib.util, io
spec=importlib.util.spec_from_file_location('z','../cycle-mask-review/verify_cycle_v2.py')
m=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(m)

n=ctx+len(graph)
mask={(i,i) for i in range(ctx)}
faces=[]
for e,(a,b,_,_) in enumerate(graph,ctx):
    rows=(a,e,b);cols=(e,a,b)
    cycle=tuple((rows[i],cols[j]) for i,j in m.qout)
    faces.append(cycle)
    mask.update(cycle)
mask=sorted(mask)
slot={p:i for i,p in enumerate(mask)}
assert len(mask)==141 and n==51
# Exhaustively list every simple four-cycle and six-cycle in the mask.
a2=[set() for _ in range(2*n)]
for i,j in mask:
    a2[i].add(n+j);a2[n+j].add(i)
def cycles_of_len(k):
    val=set()
    def scan(path):
        u=path[-1]
        if len(path)==k:
            if path[0] in a2[u]:
                edges=[(p,q-n) if p<n else (q,p-n)
                       for p,q in zip(path,path[1:]+path[:1])]
                val.add(frozenset(edges))
        else:
            for v in a2[u]:
                if v>path[0] and v not in path:scan(path+[v])
    for u in range(2*n):scan([u])
    return val
assert not cycles_of_len(4)
assert cycles_of_len(6)==set(map(frozenset,faces))

# Uniform rational rank-one factoring on an integral ray, repeated
# across the two coordinate copies. Noncommutative multiplication
# order is fixed by the A leg followed by the B leg.
tape=[]
def term(A,B,C):
    assert A and B and C
    tape.append((dict(A),dict(B),dict(C)))
def enc(X,axis,w,copy,right):
    ans={}
    for i,coef in enumerate(X):
        if not coef:continue
        for u,v in enumerate(w):
            if v:ans[axis[i]*8+4*copy+u]=Q(coef*v,dot(w,w) if right else 1)
    return ans
for e,((a,b,W,V),cycle) in enumerate(zip(graph,faces),ctx):
    rows=(a,e,b);cols=(e,a,b)
    for w in W:
        for i in range(11):
            A={};B={}
            for copy in range(2):
                A.update(enc(m.L[i][copy::2],rows,w,copy,False))
                B.update(enc(m.R[i][copy::2],cols,w,copy,True))
            term(A,B,{slot[p]:m.O[t][i] for t,p in enumerate(cycle) if m.O[t][i]})
    for i,j in cycle:
        if i==j:continue
        for v in V:
            for copy in range(2):
                term(enc([1],[i],v,copy,False),enc([1],[j],v,copy,True),{slot[i,j]:1})
assert len(tape)==1086
# Full ordered coefficient identity. Comparing the complete sparse
# support also verifies all unvisited zero Brent positions.
exact=defaultdict(Q)
for A,B,C in tape:
    for a,b,c in product(A,B,C):exact[a,b,c]+=A[a]*B[b]*C[c]
want={(i*8+k,j*8+k,slot[i,j]):1 for i,j in mask for k in range(8)}
assert {i:v for i,v in exact.items() if v}==want
maximum_den=max(x.denominator for T in tape for F in T for x in F.values())
assert maximum_den==4
def factors(T):
    return [[[i,str(v)] for i,v in sorted(f.items())] for f in T]
data={'shape':[n,8,n],'output_mask':mask,'terms':[factors(T) for T in tape]}
raw=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
if len(sys.argv)>1:
    with open(sys.argv[1],'x') as out:out.write(raw)
print(json.dumps(dict(context_vertices=ctx,context_edges=len(graph),mask_edges=len(mask),
    outer_side=n,inner_width=8,brent_positions=(8*n)**2*len(mask),nonzero_brent=len(want),
    all_four_cycles=0,all_six_cycles=len(faces),matching=len(mat),
    classical=8*len(mask),coordinate_cycle_budget=8*len(mask)-4*len(mat),
    oblique_budget=len(tape),maximum_coefficient_denominator=maximum_den,
    tape_sha256=hashlib.sha256(raw.encode()).hexdigest()),sort_keys=True))
