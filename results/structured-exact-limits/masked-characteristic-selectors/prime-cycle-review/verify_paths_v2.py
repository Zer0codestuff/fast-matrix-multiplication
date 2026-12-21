"""Exact modular C6-mask fixture and prime-uniform Paley source checks."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import contextlib, hashlib, io, json, runpy
from pathlib import Path

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def legendre(x,p):
    if not x%p:return 0
    return 1 if pow(x%p,(p-1)//2,p)==1 else -1
def conference(p):
    return [tuple([0]+[1]*p)]+[tuple([1]+[legendre(x-y,p) for y in range(p)])
                              for x in range(p)]
def paley_arithmetic(p):
    V=conference(p)
    assert len(V)==p+1 and all(dot(v,v)==p for v in V)
    assert all(dot(v,w)==0 for v,w in combinations(V,2))
    assert len(set(tuple(i for i,z in enumerate(v) if not z) for v in V))==p+1
    d=2*p
    b=2**(p+1)
    h=pow(b,-1,p)
    # First absent coordinate i forces coordinates 0,...,i-1 into S.
    def choose(n,k):
        return comb(n,k) if 0<=k<=n else 0
    counts=[h*b*choose(d-i-1,p+1-i) for i in range(d)]
    assert sum(counts)==h*b*comb(d,p+1)
    deficits=[(-n)%p for n in counts]
    added=sum(deficits)+1
    assert added%p==1 and all((n+r)%p==0 for n,r in zip(counts,deficits))
    m=sum(counts)+added
    nonaxes=4*p*h
    axes=h*b*comb(d-1,p+1)+added
    assert axes%p==nonaxes%p==0 and m%p==1
    nmatch=sum((n+r)//p for n,r in zip(counts,deficits))
    assert nmatch==(m-1)//p
    assert d*m == d*axes + comb(d,p)*2**(p-1)*nonaxes

    if p<=5:
        # Explicitly expand all parent contexts to falsify the orbit census.
        occurrence=Counter()
        assignment=Counter()
        for S in combinations(range(d),p+1):
            absent=[i for i in range(d) if i not in S]
            assignment[absent[0]]+=b*h
            for sign in product((-1,1),repeat=p+1):
                rays=[]
                for v in V:
                    ray=tuple((i,w*z) for i,w,z in zip(S,v,sign) if w)
                    first=ray[0][1]
                    rays.append(tuple((i,first*w) for i,w in ray))
                assert len(set(rays))==p+1
                occurrence.update({r:h for r in rays})
                occurrence.update({((i,1),):h for i in absent})
        assert [assignment[i] for i in range(d)]==counts
        for i in range(d):
            occurrence[((i,1),)]+=added
        assert Counter(occurrence.values())==Counter({axes:d,nonaxes:comb(d,p)*2**(p-1)})

    # Independently check the path weights on a synthetic single hyperedge.
    S=list(range(p))
    n,x,w,E=lift_paths(p,[None]*p,[(S,(),(),True)],expect_global_nonzero=False)
    assert n==p+4*(p-1) and len(E)==4*(p-1)+1
    assert len({i for T,B,C,t in E if t for i in T})==n
    return dict(p=p,contexts=m,axis_mult=axes,nonaxis_mult=nonaxes,
                m_mod_p=m%p,axis_basis_replicates=added,sign_chart_replicates=h,
                matching=nmatch,explicit_census=p<=5)

def native_bases():
    data=json.loads(Path('bases.json').read_text())
    C=[tuple(map(tuple,B)) for n,B in data for _ in range(n)]
    assert len(C)==43 and all(len(B)==6 for B in C)
    assert all(dot(v,w)==0 for B in C for v,w in combinations(B,2))
    assert {dot(w,w) for B in C for w in B}=={1,3}
    p=3
    occ=defaultdict(list)
    for t,B in enumerate(C):
        for w in B:occ[w].append(t)
    assert len(occ)==57 and all(len(v)%p==0 for v in occ.values())
    axes=tuple(w for w in sorted(occ) if dot(w,w)==1)
    dp={(0,)*6:(0,())}
    for B in C:
        U={}
        for r,(d,A) in dp.items():
            for i in [-1]+[j for j,w in enumerate(axes) if w in B]:
                S=list(r)
                if i>=0:S[i]=(S[i]+1)%p
                S=tuple(S);z=(d+(i<0),A+(i,))
                if S not in U or z<U[S]:U[S]=z
        dp=U
    missing,choice=dp[(0,)*6]
    assert missing==1
    selected={w:[i for i,x in enumerate(choice) if x>=0 and axes[x]==w] for w in axes}
    base=[]
    for w,positions in sorted(occ.items()):
        yes=selected.get(w,[])
        no=[x for x in positions if x not in yes]
        for S,t in ((yes,True),(no,False)):
            assert len(S)%p==0
            for i in range(0,len(S),p):
                a=tuple(S[i:i+p]);assert len(set(a))==p
                comp=tuple(v for v in C[a[0]] if v!=w)
                base.append((a,w,comp,t))
    assert (len(base),sum(t for a,w,c,t in base))==(86,14)
    return C,base

def projector(B,d):
    return tuple(sum(Q(w[i]*w[j],dot(w,w)) for w in B) for i,j in product(range(d),repeat=2))

def lift_paths(p,C,base,expect_global_nonzero=True):
    """Variable nodes are C6 slots; path edges are shared-output contexts."""
    M=len(C)
    x=[Q(1,2*p)]*M
    w=[1]*M
    cyc=[]
    for other,v,comp,selected in base:
        assert len(other)==p and len(set(other))==p
        L=4*(p-1)
        internal=list(range(M,M+L))
        M+=L
        for i in range(1,p):
            x.extend(map(Q,[Q(p-i,2*p),Q(i,2*p),Q(p-i,2*p),Q(i,2*p)]))
            w.extend([-i,i,-i,i])
        for j in range(L+1):
            st=[]
            if j:st.append(internal[j-1])
            if j<L:st.append(internal[j])
            if j%4==0:st.append(other[j//4])
            assert len(st) in (2,3)
            take=tuple(sorted(st))
            assert sum(x[i] for i in take)==Q(1,2)
            assert sum(w[i] for i in take)%p==0
            cyc.append((take,(v,) if j%2==0 else comp,comp if j%2==0 else (v,),
                        selected if j%2==0 else not selected))
    assert (len(x),len(w))==(M,M)
    assert sum(w)%p==len(C)%p
    assert bool(sum(w)%p)==expect_global_nonzero
    assert min(x)==Q(1,2*p)
    return M,x,w,cyc

def build_mask(M,cycles):
    """Exactly one C6 per variable; any 2-context cycle gets private endpoints."""
    n=M+sum(len(S)==2 for S,B,E,t in cycles)
    R=[{i} if i<M else set() for i in range(n)]
    Qs=[set(x) for x in R]
    expected=set()
    private=M
    for S,B,E,t in cycles:
        if len(S)==2:
            a,b=S
            edges=((a,private),(private,a),(b,private),(private,b))
            expected.add((a,b,private));private+=1
        else:
            a,b,c=S
            edges=((a,b),(b,c),(c,a))
            expected.add((a,b,c))
        for a,b in edges:
            assert b not in R[a]
            R[a].add(b);Qs[b].add(a)
    assert private==n and len(expected)==len(cycles)
    J=[{} for _ in range(n)]
    for j,S in enumerate(Qs):
        for a,b in combinations(S,2):
            assert b not in J[a] and a not in J[b]
            J[a][b]=j;J[b][a]=j
    found=set()
    for a,N in enumerate(J):
        for b,j in N.items():
            if b<=a:continue
            for c,k in J[b].items():
                l=N.get(c)
                if c>b and l is not None and len({j,k,l})==3:found.add((a,b,c))
    assert found==expected
    return n,sum(map(len,R)),len(found)

def full():
    p=3
    C,bas=native_bases()
    M,x,w,cyc=lift_paths(p,C,bas)
    n,edge,six=build_mask(M,cyc)
    d,D=6,12
    I=tuple(Q(i==j) for i,j in product(range(d),repeat=2))
    cache={}
    def get(B):
        if B not in cache:cache[B]=projector(B,d)
        return cache[B]
    terms=[[] for _ in range(M)]
    match=Counter()
    sha=hashlib.sha256()
    private=0
    for S,B,V,t in cyc:
        P,Q0=get(B),get(V)
        assert tuple(u+v for u,v in zip(P,Q0))==I
        for i in S:terms[i].append(P)
        if t:
            for i in S:match[i]+=1
        private+=6-len(S)
        sha.update(repr((S,B,t)).encode()+b'\n')
    assert len(match)==M-1 and max(match.values())==1
    missing=(set(range(M))-set(match)).pop()
    assert x[missing]==min(x)==Q(1,2*p) and missing<len(C)
    assert sum(w)%p==1
    for T in terms:
        assert tuple(sum(P[i] for P in T) for i in range(d*d))==I
    # Verify the local signed bilinear kernel independently before its
    # ordered substitution; matrix certificates cover all macro Brent.
    with contextlib.redirect_stdout(io.StringIO()):
        c6=runpy.run_path('../cycle-mask-review/verify_cycle_v2.py')
    assert len(c6['L'])==11
    rational=sum(11*len(B)+(6-len(S))*(D-2*len(B)) for S,B,V,t in cyc)
    assert rational==private*D+sum((1-r) for r in x)*D
    char3=rational+D//(2*p)
    assert char3==D*edge-6*sum(t for S,B,V,t in cyc)
    # The rational compiler accepts every modulus coprime to p; there are
    # no hidden denominators in the local leaf or the beam basis.
    assert {a.denominator for B in cache.values() for a in B}<={1,p}
    return dict(p=p,outer_size=n,contexts=M,cycles=six,contracted=D,mask_edges=edge,
                coefficient_positions=(n*D)**2*edge,maximum_denominator=3,
                generic=rational,char3_and_Z=char3,literal=D*edge,
                compact_gate_sha256=sha.hexdigest())
print(json.dumps(dict(fixture=full(),paley_checks=[paley_arithmetic(p) for p in (3,5,7,11,13,17)]),sort_keys=True))
