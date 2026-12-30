#!/usr/bin/env python3
"""Finite exact controls for the degree-free structural theorem."""
from itertools import combinations, product
from collections import defaultdict, Counter
import json, random

C=Counter()
R=random.Random(301654)

def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b

def nest(e,f):
    a,b=e;c,d=f
    return a<c<d<b or c<a<b<d

def valid_page(E, typ):
    for e,f in combinations(E,2):
        assert not (cross(e,f) if typ=='S' else nest(e,f))
        C['literal_page_pairs']+=1

def chain(P,sgn):
    # Literal strict coordinate sequence; ties never count.
    A=sorted(P)
    val=[]; seq=[]
    for i,(x,y) in enumerate(A):
        z=max((j for j,(u,v) in enumerate(A[:i]) if u<x and sgn*v<sgn*y),
              key=lambda j:val[j],default=None)
        val.append(1 if z is None else val[z]+1)
        seq.append([A[i]] if z is None else seq[z]+[A[i]])
        C['strict_chain_points']+=1
    return max(seq,key=len,default=[])

def ranks(P,sgn):
    A=sorted(P); D={}
    for x,y in A:
        D[x,y]=1+max((v for (u,z),v in D.items() if u<x and sgn*z<sgn*y),default=0)
    return D

def thick_pair(groups,mode):
    E=[e for g in groups for e in g]
    assert len({v for e in E for v in e})==2*len(E)
    for i,g in enumerate(groups):
        for e,f in combinations(g,2):
            assert (cross(e,f) if mode=='R' else nest(e,f))
            C['physical_thick_inside_pairs']+=1
        for h in groups[:i]:
            for e in g:
                for f in h:
                    assert (nest(e,f) if mode=='R' else cross(e,f))
                    C['physical_thick_across_pairs']+=1

def thick_sep(P,n,m,t):
    E=set(P); k=t*t
    for A in combinations(range(n),k):
        for B in combinations(range(m),k):
            for mode in ('T','R'):
                G=[]
                for i in range(t):
                    jj=[i*t+t-1-j if mode=='T' else (t-1-i)*t+j for j in range(t)]
                    G.append([(A[i*t+j],B[jj[j]]) for j in range(t)])
                C['literal_separated_thick_patterns']+=1
                if all(e in E for g in G for e in g):
                    thick_pair([[(a,n+b) for a,b in g] for g in G],mode)
                    return True
    return False

def thick_general(E,n,t):
    E=set(E);k=t*t
    for V in combinations(range(n),2*k):
        for mode in ('T','R'):
            G=[]
            for i in range(t):
                jj=[i*t+t-1-j if mode=='T' else (t-1-i)*t+j for j in range(t)]
                G.append([(V[i*t+j],V[k+jj[j]]) for j in range(t)])
            C['literal_general_thick_patterns']+=1
            if all(e in E for g in G for e in g):
                thick_pair(G,mode);return True
    return False

def contains(r,s):
    a,b,c,d=r;w,x,y,z=s
    return a<=w<=x<=b and c<=y<=z<=d

def disjoint(r,s):
    a,b,c,d=r;w,x,y,z=s
    return (b<w or x<a) and (d<y or z<c)

def heavy_rects(P,n,m,t):
    H=[]
    for a,b in combinations(range(n+1),2):
        for c,d in combinations(range(m+1),2):
            K=[(x,y) for x,y in P if a<=x<b and c<=y<d]
            C['literal_grid_rectangles']+=1
            if len(K)>=t and len(chain(K,1))>=t and len(chain(K,-1))>=t:
                H.append((a,b-1,c,d-1))
    # Every heavy rectangle contains a minimal one. Exact controls use minimal family only.
    M=[h for h in H if not any(s!=h and contains(h,s) for s in H)]
    for h in H:
        assert any(contains(h,s) for s in M)
        C['heavy_minimal_cover']+=1
    return H,M

def pierce(r,Z,n):
    a,b,c,d=r
    return any(a<=z<=b if z<n else c<=z-n<=d for z in Z)

def finite_cuts(M,n,m,cap):
    # Exhaustive finite witness check, not an algorithmic complexity claim.
    for k in range(min(n+m,cap)+1):
        for Z in combinations(range(n+m),k):
            C['literal_coordinate_subsets']+=1
            if all(pierce(h,Z,n) for h in M):return Z
    assert False

def packing_witness(M,k):
    def go(A,T):
        if len(T)>=k:return T
        if len(A)<k-len(T):return None
        for i,x in enumerate(A):
            B=[y for y in A[i+1:] if disjoint(x,y)]
            C['literal_disjoint_projection_pairs']+=len(A)-i-1
            U=go(B,T+[x])
            if U is not None:return U
        return None
    return go(M,[])

def pack_to_thick(P,M,n,t):
    A=sorted(M); # all projections distinct and disjoint
    B=[(r[0],r[2]) for r in A]; by={r[0]:r for r in A}
    Q=chain(B,1);sgn=1
    if len(Q)<t:Q=chain(B,-1);sgn=-1
    assert len(Q)>=t
    G=[]
    for x,y in Q[:t]:
        a,b,c,d=by[x]
        K=[p for p in P if a<=p[0]<=b and c<=p[1]<=d]
        W=chain(K,-sgn)[:t]
        assert len(W)==t
        G.append([(u,n+v) for u,v in W])
    thick_pair(G,'T' if sgn==1 else 'R')
    C['physical_rectangle_thick_witnesses']+=1

def separated(P,n,m,t, positive=None):
    if positive is None:positive=thick_sep(P,n,m,t)
    H,M=heavy_rects(P,n,m,t)
    pack=packing_witness(M,(t-1)**2+1)
    if pack is not None:
        assert positive
        pack_to_thick(P,pack,n,t)
    if positive:
        C['separated_positive_patterns']+=1
        return
    assert pack is None
    Z=finite_cuts(M,n,m,2*(t-1)**2)
    assert all(pierce(h,Z,n) for h in H)
    C['actual_heavy_rectangles_pierced']+=len(H)
    X={z for z in Z if z<n};Y={z-n for z in Z if z>=n}
    pages=defaultdict(list);cells=defaultdict(list)
    for x,y in P:
        if x in X:pages['Q','x',x].append((x,n+y))
        elif y in Y:pages['Q','y',y].append((x,n+y))
        else:
            i=sum(a<x for a in X);j=sum(b<y for b in Y)
            cells[i,j].append((x,y))
    for (i,j),A in cells.items():
        up=chain(A,1);dn=chain(A,-1)
        assert len(up)<t or len(dn)<t
        q=len(dn)<t
        D=ranks(A,-1 if q else 1)
        for (x,y),k in D.items():
            assert 1<=k<t
            pages['Q' if q else 'S','diag',i-j if q else i+j,k].append((x,n+y))
        C['literal_cell_rank_entries']+=len(A)
    assert sorted(e for E in pages.values() for e in E)==sorted((x,n+y) for x,y in P)
    h=len(Z)
    assert len(pages)<=h+2*(t-1)*(h+1)
    for key,E in pages.items():valid_page(E,key[0])
    C['separated_negative_actual_page_covers']+=1

for n,m in ((1,4),(2,4),(3,3),(3,4),(4,3)):
    P=list(product(range(n),range(m)))
    for mask in range(1<<len(P)):
        E=[p for i,p in enumerate(P) if mask>>i&1]
        separated(E,n,m,2)
for k in range(500):
    n,m=R.randrange(4,8),R.randrange(4,8);t=2 if k<440 else 3
    d=R.choice((.12,.24,.4,.7))
    E=[p for p in product(range(n),range(m)) if R.random()<d]
    separated(E,n,m,t)
# Genuine ES threshold geometry, including distinct-coordinate strict witnesses.
for t in (2,3,4):
    q=(t-1)**2+1
    for z in range(20):
        perm=list(range(q));R.shuffle(perm)
        P=[]; M=[];b=2*t
        for i,j in enumerate(perm):
            # Two literal disjoint opposite chains in each block.
            P.extend((i*b+a,j*b+a) for a in range(t))
            P.extend((i*b+t+a,j*b+2*t-1-a) for a in range(t))
            M.append((i*b,(i+1)*b-1,j*b,(j+1)*b-1))
        assert all(disjoint(a,b) for a,b in combinations(M,2))
        pack_to_thick(P,M,q*2*t,t)

def twist(E,n,t=None):
    # A strict twist shares a cut. Independent strict-chain computation.
    best=[]
    for cut in range(1,n):
        A=[(a,b) for a,b in E if a<cut<=b]
        B=chain(A,1)
        if len(B)>len(best):best=B
        if t is not None and len(best)>=t:return best
    return best

def transfer_control(groups,t):
    # Each input group is a real separated queue belonging to a right-centered
    # quotient star with pairwise disjoint quotient vertices. Different stars
    # are assumed to be a quotient stack (literal checked below).
    P=[];tail=[]; witness={}
    for G in groups:
        A=sorted(G);valid_page(A,'Q')
        k=0
        while k<len(A) and len(chain(A[:k+1],1))<t:k+=1
        assert len(chain(A[:k],1))<t
        P.extend((e,i) for i,e in enumerate(A[:k]))
        for e in A[k:]:
            W=chain(A[:k]+[e],1)
            assert len(W)==t and W[-1]==e
            witness[e]=W
            tail.append(e)
            C['literal_suffix_twists']+=1
    for i,G in enumerate(groups):
        for H in groups[:i]:
            for e in G:
                for f in H:
                    assert not cross(e,f)
                    C['quotient_star_no_cross_pairs']+=1
    D={}
    for e in sorted(tail,key=lambda e:(e[0],-e[1])):
        D[e]=1+max((v for f,v in D.items() if f[0]<e[0]<e[1]<f[1]),default=0)
    for e,f in combinations(tail,2):
        if nest(e,f):assert D[e]!=D[f]
        C['literal_suffix_nesting_rank_pairs']+=1
    # Select physical t-rainbows, if present, and expand strict witnesses.
    for A in combinations(tail,t):
        if all(nest(e,f) for e,f in combinations(A,2)):
            thick_pair([witness[e] for e in A],'R')
            C['literal_star_thick_expansions']+=1
    # Prefix pages: local strict increasing chain rank, globally no crossings.
    Q=defaultdict(list)
    for G in groups:
        A=sorted(G);k=0
        while k<len(A) and len(chain(A[:k+1],1))<t:k+=1
        for e,r in ranks(A[:k],1).items():Q[r].append(e)
    for E in Q.values():valid_page(E,'S')
    C['literal_star_prefix_suffix_controls']+=1

# Uniformly nested/disjoint quotient stars, center blocks on right, many ties.
# Each star can have one or two consecutive leaf blocks.
for t in (2,3,4):
    for z in range(200):
        s=R.randrange(2,5);w=R.randrange(2,5)
        # Star i has left blocks (2i,2i+1), right center 3s-1-i.
        # All stars strictly nested; sometimes reverse half into disjoint group.
        groups=[]
        cuts=R.randrange(1,s+1)
        for i in range(s):
            if i<cuts:
                left=2*i;center=3*cuts-1-i
            else:
                j=i-cuts;left=3*cuts+2*j;center=3*s-1-j
            A=[];x=R.randrange(2*w);y=R.randrange(w)
            while x<2*w and y<w:
                A.append((left*w+x,center*w+y))
                d=R.randrange(3)
                x+=d!=0;y+=d!=1
            groups.append(A)
        transfer_control(groups,t)

def hierarchy(E,n,t):
    # Each quotient edge stores a literal physical original-edge representative.
    H={e:e for e in E}; blocks=[(i,) for i in range(n)]
    hist=[]
    for lev in range(t):
        N=len(blocks);W=twist(H,N,t+1)
        hist.append((H,blocks,W))
        if lev==t-1 and len(W)>=t+1:
            # Descend by the unused last left endpoint to obtain actual nested groups.
            G=[];U=W
            for j in range(lev,-1,-1):
                M,B,_=hist[j]
                assert len(U)>=t+1
                U=U[:t+1];A=sorted(U)[:t]
                G.append([M[e] for e in A])
                if j:
                    z=sorted(U)[t][0]
                    _,prev,_=hist[j-1]
                    region=set(B[z])
                    members={i for i,b in enumerate(prev) if set(b)<=region}
                    E0=[e for e in hist[j-1][0] if all(v in members for v in e)]
                    U=twist(E0,len(prev),t+1)
            thick_pair(G,'R')
            C['literal_hierarchy_thick_expansions']+=1
            return
        if len(W)<t+1:
            C['literal_hierarchy_stop']+=1
            return
        I=[];a=0
        for b in range(1,N+1):
            K=[e for e in H if a<=e[0]<e[1]<b]
            if len(twist(K,N,t+1))>=t+1:
                I.append(tuple(range(a,b)));a=b
        if a<N:I.append(tuple(range(a,N)))
        B=[];rep={}
        for i,J in enumerate(I):
            K=[e for e in H if e[0] in J and e[1] in J]
            W=twist(K,N,t+2)
            assert len(W)<t+2
            C['actual_quotient_intervals']+=1
            B.append(tuple(x for j in J for x in blocks[j]))
            for j in J:rep[j]=i
        H1={}
        for (a,b),e in H.items():
            if rep[a]!=rep[b]:
                H1.setdefault((rep[a],rep[b]),e)
                assert e[0] in B[rep[a]] and e[1] in B[rep[b]]
                C['actual_physical_quotient_edges']+=1
        H,blocks=H1,B

# Random general graphs, positive explicit hierarchy instances, and repeated
# quotient nesting depth. Small general forbidden-pattern checks are literal.
for k in range(230):
    n=R.randrange(4,14);t=2 if k<190 else 3
    E=[e for e in combinations(range(n),2) if R.random()<R.choice((.1,.3,.5))]
    thick_general(E,n,t)
    hierarchy(E,n,t)
for t in (2,3):
    for k in range(5):
        n=(2*t+3)**t
        # Construct recursively nested blocks with (t+1)-twists of actual edges,
        # but keep graph small enough for brute strict-chain controls.
        if n>65:continue
        E=list(combinations(range(n),2)) if k==0 else []
        if k:
            E=[e for e in combinations(range(n),2) if R.random()<.25]
        hierarchy(E,n,t)

# Literal t-level recursive quotient examples with exact complete interval blocks.
for t in (2,3):
    q=2*(t+1);n=q**t;E=set()
    for lev in range(t):
        cell=q**lev; span=q*cell
        for a in range(0,n,span):
            for j in range(t+1):
                E.add((a+j*cell, a+(t+1+j)*cell))
    before=C['literal_hierarchy_thick_expansions']
    hierarchy(sorted(E),n,t)
    assert C['literal_hierarchy_thick_expansions']==before+1
    C['explicit_recursive_hierarchy_controls']+=1

assert C['literal_star_thick_expansions']>0
assert C['separated_negative_actual_page_covers']>0
assert C['physical_rectangle_thick_witnesses']>0
assert C['actual_physical_quotient_edges']>0
print(json.dumps({'counts':dict(sorted(C.items())),'total_checks':sum(C.values())},sort_keys=True,indent=2))

