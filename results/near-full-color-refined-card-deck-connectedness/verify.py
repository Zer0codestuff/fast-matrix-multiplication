#!/usr/bin/env python3
"""Exact finite abstract graph controls; no external graph implementation/data."""
from itertools import product
from collections import Counter
import json

checks=Counter()
instances=[]

def check(val,key,n=1):
    assert val,key
    checks[key]+=n

def bits(x):
    while x:
        z=x&-x
        yield z.bit_length()-1
        x^=z

def projective(q):
    xs=[]
    for j in range(4):
        for tail in product(range(q),repeat=3-j):
            xs.append((0,)*j+(1,)+tail)
    return xs

def orth(x,y,q):
    return (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2])%q==0

def addedge(rows,a,b):
    assert a!=b and not (rows[a]>>b)&1 and not (rows[b]>>a)&1
    rows[a]|=1<<b; rows[b]|=1<<a

def deledge(rows,a,b):
    assert a!=b and (rows[a]>>b)&1 and (rows[b]>>a)&1
    rows[a]^=1<<b; rows[b]^=1<<a

def connected(rows,mask):
    if not mask: return False
    seen=mask&-mask; front=seen
    while front:
        nxt=0
        for u in bits(front): nxt|=rows[u]
        front=nxt&mask&~seen
        seen|=front
    return seen==mask

def stable_signature(rows,mask,round_limit=None):
    """Literal canonical ordered equitable quotient; old color retained."""
    cells=[mask]; vertices=list(bits(mask))
    maxiter=len(vertices) if round_limit is None else round_limit
    for _ in range(maxiter):
        groups={}
        for i,C in enumerate(cells):
            for v in bits(C):
                key=(i,tuple((rows[v]&D).bit_count() for D in cells))
                groups[key]=groups.get(key,0)|(1<<v)
        new=[groups[k] for k in sorted(groups)]
        if len(new)==len(cells):
            assert new==cells
            break
        cells=new
    # stable quotient invariant; for a specified round limit the partition
    # alone may not be stable, so use synchronized global rounds separately.
    sizes=tuple(C.bit_count() for C in cells)
    Q=[]
    for C in cells:
        v=(C&-C).bit_length()-1
        q=tuple((rows[v]&D).bit_count() for D in cells)
        for u in bits(C):
            check(tuple((rows[u]&D).bit_count() for D in cells)==q,
                  "stable_literal_equitable")
        Q.append(q)
    return sizes,tuple(Q)

def synch_colors(g,h,r):
    n=len(g)
    rows=[*g,*[x<<n for x in h]]
    cols=[0]*(2*n)
    hist=[]
    for j in range(r):
        k=max(cols)+1
        masks=[0]*k
        for v,c in enumerate(cols): masks[c]|=1<<v
        sig=[(cols[v],tuple((a&C).bit_count() for C in masks))
             for v,a in enumerate(rows)]
        d={x:i for i,x in enumerate(sorted(set(sig)))}
        cols=[d[x] for x in sig]
        hist.append(Counter(cols[:n])==Counter(cols[n:]))
    return hist

for q in (3,5,7,11,13):
    pts=projective(q)
    m=q**3+q*q+q+1
    d=q*(q+1)
    lam=q-1
    mu=q+1
    s=q*q+q+1
    n=m+s
    check(len(pts)==m and len(set(pts))==m,"projective_line_census")
    for x in pts:
        check(x[next(j for j in range(4) if x[j])]==1,"canonical_line")
        check(orth(x,x,q),"alternating_form")
    L=[0]*m
    for i,x in enumerate(pts):
        for j in range(i):
            val=orth(x,pts[j],q)
            check(val==orth(pts[j],x,q),"symmetric_orthogonality")
            if val: addedge(L,i,j)
    for i in range(m):
        check(L[i].bit_count()==d,"L_actual_degree")
        for j in range(i):
            c=(L[i]&L[j]).bit_count()
            check(c==(lam if (L[i]>>j)&1 else mu),"L_actual_common_neighbors")
    M=(1<<m)-1
    A0=((1<<(q+1))-1)<<m
    B0=((1<<(q*q))-1)<<(m+q+1)
    S=A0|B0
    allmask=M|S
    H=L+[0]*s
    # Complete low graph except pairs (0,1),(2,3),...; all high edges
    # and all cross edges are present.
    for i in range(m,n):
        for j in range(m,i):
            if (i<m+q+1 and j<m+q+1 and
                (i-m)//2==(j-m)//2): continue
            addedge(H,i,j)
    for u in bits(A0):
        check((H[u]&A0).bit_count()==q-1 and (H[u]&B0).bit_count()==q*q,
              "S_actual_low_quotient")
    for u in bits(B0):
        check((H[u]&A0).bit_count()==q+1 and (H[u]&B0).bit_count()==q*q-1,
              "S_actual_high_quotient")
    a=0
    b=next(bits(L[a]))
    c=m+q+1
    e=c+1
    G=H.copy()
    deledge(G,a,b); deledge(G,c,e); addedge(G,a,c); addedge(G,b,e)
    for v in range(n):
        check(G[v].bit_count()==H[v].bit_count(),"literal_degree_preservation")
    check(connected(G,allmask),"G_connected")
    check(not connected(H,allmask),"H_disconnected")
    check(synch_colors(G,H,3)==[True,True,False],"original_three_round_separation")
    D=lambda r,v,mask: (r[v]&mask).bit_count()
    tau0=(q+1)**2
    tau1=q*q*(q+1)
    safe_mask=M&~(L[a]|L[b])
    check(safe_mask.bit_count()==q*q*(q-1),"exact_safe_census")
    for v in range(n):
        mask=allmask^(1<<v)
        check(connected(G,mask),"all_G_cards_connected")
        check(not connected(H,mask),"all_H_cards_disconnected")
        if v<m:
            A=L[v]|A0
            B=mask^A
            check(A.bit_count()==tau0 and B.bit_count()==tau1,"H_actual_card_sizes")
            for u in bits(A):
                check(D(H,u,A)==q-1 and D(H,u,B)==q*q,
                      "H_actual_low_cell")
            for u in bits(B):
                check(D(H,u,A)==q+1 and D(H,u,B)==q*q-1,
                      "H_actual_high_cell")
            if (safe_mask>>v)&1:
                for u in bits(A):
                    check(D(G,u,A)==q-1 and D(G,u,B)==q*q,
                          "G_safe_actual_low_cell")
                for u in bits(B):
                    check(D(G,u,A)==q+1 and D(G,u,B)==q*q-1,
                          "G_safe_actual_high_cell")
            else:
                AG=G[v]|A0 # v in L and no low neighbor; exact low set
                BG=mask^AG
                for u in bits(AG):
                    check(D(G,u,mask)==d-1,"actual_unsafe_low_degree")
                for u in bits(BG):
                    check(D(G,u,mask)==d,"actual_unsafe_high_degree")
                if v==a or v==b:
                    u=next(bits(A0))
                    check(D(G,u,AG)==q,"unsafe_endpoint_witness")
                else:
                    if (L[a]>>v)&1: u=c
                    else:
                        check((L[b]>>v)&1,"unsafe_neighbor_choice")
                        u=e
                    check((BG>>u)&1 and D(G,u,AG)==q+2,
                          "unsafe_neighbor_witness")
        else:
            check(any(D(G,u,mask)==d-2 for u in bits(A0&mask)),
                  "G_S_deletion_degree_obstruction")
            check(any(D(H,u,mask)==d-2 for u in bits(A0&mask)),
                  "H_S_deletion_degree_obstruction")
            for u in range(m):
                check(D(H,u,mask)==d,"H_S_card_intact_regular_component")
    # Full actual multiset intersection by independent canonical stable
    # equitable quotient on three small graphs. This does not rely on
    # the analytic safe/unsafe classification.
    overlap=None
    if q<=7:
        gd=Counter(); hd=Counter()
        for v in range(n):
            mask=allmask^(1<<v)
            gd[stable_signature(G,mask)]+=1
            hd[stable_signature(H,mask)]+=1
        inter=gd&hd
        overlap=sum(inter.values())
        check(len(inter)==1 and overlap==q*q*(q-1),"independent_exact_overlap")
    instances.append({"q":q,"n":n,"m":m,"d":d,"common":q*q*(q-1),
                      "explicit_stable_deck_overlap":overlap})

# Algebraic asymptotic guards on arbitrarily large integer parameters are
# pure formula checks, not claims about fields of composite non-prime-power order.
for q in list(range(3,4096,2))+[2**k+1 for k in range(12,513)]:
    n=q**3+2*q*q+2*q+2
    m=q**3+q*q+q+1
    d=q*(q+1)
    b=m-(2*d-(q-1))
    r=n-b
    check(b==q*q*(q-1) and r==3*q*q+2*q+2,"formula_guard")
    check(r<=4*q*q and r**3<=64*n*n,"asymptotic_deficit_guard")


# Independent small finite mathematical census of the universal upper.
# Canonicalize by exhaustive individualization of non-twin stable cells.
# This is only a finite fixture, not a reconstruction algorithm claim.
def refine_all(rows,cs):
    while True:
        k=max(cs)+1
        masks=[0]*k
        for v,c in enumerate(cs): masks[c]|=1<<v
        sig=[(cs[v],tuple((a&C).bit_count() for C in masks))
             for v,a in enumerate(rows)]
        dic={val:i for i,val in enumerate(sorted(set(sig)))}
        ds=[dic[x] for x in sig]
        if len(dic)==k: return ds
        cs=ds

def canonical(rows):
    n=len(rows)
    def recurse(cs):
        cs=refine_all(rows,cs)
        cells=[[] for _ in range(max(cs)+1)]
        for v,c in enumerate(cs): cells[c].append(v)
        branch=None
        for C in cells:
            if len(C)<2: continue
            v0=C[0]
            if any((rows[v0]&~((1<<v0)|(1<<v))) !=
                   (rows[v]&~((1<<v0)|(1<<v))) for v in C[1:]):
                branch=C; break
        if branch is None:
            order=[v for C in cells for v in C]
            return tuple(sum(((rows[v]>>u)&1)<<i for i,u in enumerate(order))
                         for v in order)
        best=None
        for v in branch:
            tmp=[2*c for c in cs]; tmp[v]+=1
            dic={v:i for i,v in enumerate(sorted(set(tmp)))}
            ans=recurse([dic[x] for x in tmp])
            if best is None or ans<best: best=ans
        return best
    return recurse([0]*n)

census=[]
reps={(0,)}
graph_counts={2:2,3:4,4:11,5:34,6:156,7:1044}
for n in range(2,8):
    nxt=set()
    for old in reps:
        for mask in range(1<<(n-1)):
            rows=tuple(a|(((mask>>v)&1)<<(n-1)) for v,a in enumerate(old))+(mask,)
            nxt.add(canonical(rows))
    reps=nxt
    check(len(reps)==graph_counts[n],"small_graph_canonical_census")
    if n<3: continue
    mask=(1<<n)-1
    conn=[]; disc=[]
    for G in sorted(reps):
        if connected(G,mask):
            deck=Counter(stable_signature(G,mask^(1<<v))
                         for v in range(n) if connected(G,mask^(1<<v)))
            conn.append(deck)
        else:
            deck=Counter(stable_signature(G,mask^(1<<v)) for v in range(n))
            disc.append(deck)
    maxb=0
    for A in conn:
        for B in disc:
            b=sum((A&B).values()); r=n-b
            check(2*r*r>=n-1,"universal_connected_card_small_census")
            maxb=max(maxb,b)
    census.append({"n":n,"graphs":len(reps),"connected_graphs":len(conn),
                   "disconnected_graphs":len(disc),"max_matched_connected_cards":maxb,
                   "pairs":len(conn)*len(disc)})

# Literal virtual upper-case arithmetic: these controls validate the
# integer implications of the inequalities, not existence of graphs.
from math import isqrt
for n in list(range(3,256))+[2**k+1 for k in range(8,129)]:
    for r in sorted({1,isqrt(n)//2,isqrt(n),2*isqrt(n),(n-1)//2,(n+1)//2,n-1}):
        if not 1<=r<n: continue
        b=n-r
        if b<=r+1:
            check(2*r*r>=n-1,"upper_small_b_arithmetic")
        else:
            if r*r>=b: check(2*r*r>=n-1,"upper_independent_arithmetic")
            if 2*r*r>=n-1: check(2*r*r>=n-1,"upper_proportional_arithmetic")

print(json.dumps({"controls":dict(sorted(checks.items())),
                  "total_controls":sum(checks.values()),
                  "actual_field_instances":instances,"universal_small_census":census,
                  "scope":"integer finite mathematical controls, not graph software benchmark or proof by test"},sort_keys=True,indent=2))
