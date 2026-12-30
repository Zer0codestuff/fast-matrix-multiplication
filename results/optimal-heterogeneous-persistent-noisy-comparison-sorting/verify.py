#!/usr/bin/env python3
"""Exact finite controls: heterogeneous persistent pairs, not empirical accuracy."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
from collections import Counter
import json
import random

C=Counter(); DIG=0
def check(v,name):
    assert v,name
    C[name]+=1
def mix(v):
    global DIG
    DIG=(1000003*DIG+int(v))%(2**127-1)
def edge(x,y): return min(x,y),max(x,y)
def dists(S):
    r={x:i+1 for i,x in enumerate(sorted(S))}
    return {x:abs(i+1-r[x]) for i,x in enumerate(S)}
def gaps(n,G):
    G=tuple(sorted(G)); F=(0,)+G
    return F,[F[i+1]-F[i]-1 for i in range(len(G))]+[n-F[-1]]
def excess(g,K):
    return [max(0,max(sum(g[max(0,j-l):min(len(g),j+l+1)])-K*(2*l+1)
                         for l in range(len(g)))) for j in range(len(g))]
def hull(z,K):
    F=[z[0]]
    for x in z[1:]: F.append(min(x,F[-1]+K))
    return F
def maxavg(e,j):
    pre=[0]
    for v in e:pre.append(pre[-1]+v)
    a=0;b=1
    for l in range(len(e)+1):
        n=pre[min(len(e),j+l+1)]-pre[max(0,j-l)];d=2*l+1
        if n*b>a*d:a,b=n,d
    return Q(a,b)
def weighted_lipschitz(g,f,L,K):
    assert len(g)==len(f) and f[0]==0 and max(f)<=L*(len(f)-1)
    assert all(abs(a-b)<=L for a,b in zip(f,f[1:]))
    Z=excess(g,K)
    charge=[Q(0) for _ in f];small=0
    for j,(g_j,f_j) in enumerate(zip(g,f)):
        if f_j<8*L:
            small+=g_j*f_j**4
            continue
        r=f_j//(4*L)
        I=list(range(max(0,j-r),min(len(f),j+r+1)))
        check(len(I)>=Q(f_j,4*L),"weighted radius count")
        for h in I:
            check(4*f[h]>=3*f_j and 4*f[h]<=5*f_j,"weighted local comparability")
            check(abs(h-j)<=Q(f[h],3*L),"weighted receiving radius")
            charge[h]+=Q(g_j*f_j**4,len(I))
    check(sum(charge)+small==sum(a*b**4 for a,b in zip(g,f)),"exact weighted redistribution")
    # Explicit conservative bound using the literal received mass, rather than a probabilistic test.
    for h,c in enumerate(charge):
        check(c<=1000*(L+K+1)**2*(1+f[h]**4+Z[h]**4),"weighted received moment guard")
    mix(sum(charge).numerator)

# Literal small permutation controls, local inverted-position mass and noiseless proxy bias.
for n in range(1,8):
    for S in permutations(range(1,n+1)):
        D=dists(S);pos={x:i+1 for i,x in enumerate(S)}
        mass={}
        for x in S:
            u=pos[x]
            inv=[z for z in S if (z<x and pos[z]>u) or (z>x and pos[z]<u)]
            M=sum(abs(pos[z]-u)**3 for z in inv)
            mass[x]=M
            for w in range(1,n+1):
                l=max(1,u-w);h=min(n,u+w)
                exact=l+sum(z<x for z in S[l-1:h] if z!=x)
                outside=sum(not (l<=pos[z]<=h) for z in inv)
                check(abs(exact-x)<=outside,"literal outside inversion bias")
                check(outside*(w+1)**3<=M,"literal cubic mass tail")
            check(all(abs(pos[x]-pos[z])<=D[x]+D[z] for z in inv),"inverted positional distance")
        check(sum(mass.values())<=64*sum(v**4 for v in D.values()),"summed local cubic inversion mass")
        cnt=[sum((i<=j)!=(z<=j) for i,z in enumerate(S,1)) for j in range(n+1)]
        check(cnt[0]==cnt[-1]==0 and all(abs(x-y)<=2 for x,y in zip(cnt,cnt[1:])),"anomaly count Lipschitz")
        if n<=5:
            weighted_lipschitz([((j+S[0])%3)*(1+cnt[j]) for j in range(n+1)],cnt,2,2)
        mix(sum(mass.values()))

# Longer local excess and weighted interval cases, including heavily concentrated gaps.
rng=random.Random(926012)
for n in (33,71,128,255,511):
    for rep in range(25):
        f=[0]
        for j in range(n):
            f.append(max(0,f[-1]+rng.randrange(-2,3) if rep%2 else f[-1]+2))
        g=[rng.randrange(0,7) for _ in f]
        for _ in range(5):g[rng.randrange(len(g))]+=rng.randrange(20,100)
        weighted_lipschitz(g,f,2,3)

# Maximum-agreement order on every tournament of up to five vertices.
orders={n:list(permutations(range(n))) for n in range(2,6)}
def maxagree(G,ask):
    # Query persistent orientations once for the literal local array.
    obs={(a,b):ask(b,a) for a,b in combinations(sorted(G),2)} # says a<b
    def sc(P):
        return sum(obs[min(a,b),max(a,b)]==(a<b) for i,a in enumerate(P) for b in P[i+1:])
    best=max(permutations(G),key=lambda P:(sc(P),tuple(-x for x in P)))
    return best,sc(best)
for n in range(2,6):
    edges=list(combinations(range(n),2))
    for bits in product((False,True),repeat=len(edges)):
        obs=dict(zip(edges,bits))
        def ask(x,y):
            # true/observed y<x, for ordered pair
            return obs[edge(x,y)] if y<x else not obs[edge(x,y)]
        L,v=maxagree(tuple(range(n)),ask)
        vals=[]
        for P in orders[n]:
            vals.append(sum(obs[edge(a,b)]==(a<b) for i,a in enumerate(P) for b in P[i+1:]))
        check(v==max(vals) and sorted(L)==list(range(n)),"exact small maximum agreement")
        mix(v)

# Exact weighted hull controls on all small partitions.
for n in range(2,12):
    for s in range(1,n):
        for G in combinations(range(1,n+1),s):
            F,g=gaps(n,G); K=2;K0=7; Z=excess(g,K)
            for i in range(s+1):
                for j in range(s+1):
                    check(abs(F[i]-F[j])<=K0*abs(i-j)+Z[j],"full gap stretch")
            star=hull(F,K0)
            z=[0]+sorted(max(0,min(n+1,x+rng.randrange(-n,n+1))) for x in G)
            H=hull(z,2*K0)
            for j in range(s+1):
                check(0<=F[j]-star[j]<=Z[j],"true lower hull")
                if j:check(0<=H[j]-H[j-1]<=2*K0,"coordinate slope")
            e=[max(0,x-y) for x,y in zip(star,z)]
            for j in range(s+1):
                check(max(0,star[j]-H[j])<=20*maxavg(e,j),"coordinate maximal domination")
            f=[abs(a-b) for a,b in zip(H,star)]
            if n<=8:weighted_lipschitz(g,f,3*K0,K)
            mix(sum(H))

# A literal single persistent tape with unknown heterogeneous rates. The algorithm
# is never supplied pair rates; they are used only to generate deterministic test data.
class Tape:
    def __init__(self,objects,p0,seed):
        rr=random.Random(seed)
        self.bits={}
        self.rates={}
        self.seen={}
        self.calls=0
        for a,b in combinations(sorted(objects),2):
            t=rr.randrange(p0+1)
            self.rates[a,b]=t
            self.bits[a,b]=int(rr.randrange(100)<t)
    def ask(self,x,y):
        assert x!=y
        e=edge(x,y);v=int(y<x)^self.bits[e]
        if e in self.seen:
            check(v==(self.seen[e] if x>y else 1-self.seen[e]),"literal repeated heterogeneous pair")
        else:self.seen[e]=v if x>y else 1-v
        self.calls+=1
        return bool(v)

def med_count(x,W,R,tape,rr):
    m=len(W)
    if m<R:return Q(m,2)
    W=list(W);rr.shuffle(W); counts=[]
    for i in range(0,m-R+1,R):
        G=W[i:i+R]+[x]
        L,v=maxagree(tuple(G),tape.ask)
        counts.append(L.index(x))
        check(0<=counts[-1]<=R,"physical sample count")
    return Q(m,R)*sorted(counts)[(len(counts)-1)//2]

def refine(S,D,tape,rr,R=4,eps=Q(1,12),dependencies=None):
    if dependencies is not None:
        intra={edge(x,y) for x,y in combinations(S,2)}
        check(not intra.intersection(dependencies),"fresh internal comparison disjointness")
    before=tape.calls
    m=len(S);V=1
    while V<2*D+1:V*=2
    labels={};selected=[]
    for u,x in enumerate(S,1):
        E=[]; w=1
        while w<=V:
            l=max(1,u-w); h=min(m,u+w)
            W=[z for z in S[l-1:h] if z!=x]
            z= l+med_count(x,W,R,tape,rr)
            E.append((w,z))
            w*=2
        k=next(i for i,(w,z) in enumerate(E) if all(abs(z-y)<=4*eps*v+2*R for v,y in E[i:]))
        check(all(abs(E[k][1]-y)<=4*eps*v+2*R for v,y in E[k:]),"physical fresh Lepski consistency")
        check(all(any(abs(z-y)>4*eps*v+2*R for v,y in E[j:]) for j,(w,z) in enumerate(E[:k])),"physical fresh Lepski minimal")
        labels[x]=min(m,max(1,E[k][1]))
        selected.append(k)
        mix(labels[x].numerator+31*k)
    order=sorted(S,key=lambda x:(labels[x],x))
    keys={x:i+1 for i,x in enumerate(sorted(S))}
    pre=sum(abs(labels[x]-keys[x])**4 for x in S)
    after=sum(v**4 for v in dists(order).values())
    check(after<=16*pre,"physical refinement score sort")
    return order,tape.calls-before,sum(k>0 for k in selected)

def mlrow(x,T,I,tape,deps):
    candidate={edge(a,b) for a in I for b in T}
    check(not candidate.intersection(deps),"external bank independent reference")
    # Entire reference is the small-size coarse branch.
    s=0;best=0;rank=0
    for j,y in enumerate(T,1):
        s+=2*tape.ask(x,y)-1
        if s>best:best=s;rank=j
    check(0<=rank<=len(T),"literal heterogeneous threshold")
    return rank

def comp(n,p0,seed):
    rr=random.Random(seed); ids=list(range(1,n+1)); rr.shuffle(ids)
    tape=Tape(ids,p0,seed+100000)
    sizes=[n]
    while sizes[-1]>8:sizes.append((sizes[-1]+1)//2)
    sizes.reverse(); S=ids[:sizes[0]]
    olddeps=set()
    fresh_cost=0;selected=0
    for m in sizes[1:]:
        A=list(S);B=ids[len(A):m]
        Ap=list(A);rr.shuffle(Ap);rr.shuffle(B)
        A1set=set(Ap[:len(Ap)//2])
        A1=[x for x in A if x in A1set]; A2=[x for x in A if x not in A1set]
        B1=B[:len(B)//2];B2=B[len(B)//2:]
        check(len(set(A1+A2+B1+B2))==m,"literal four bank partition")
        E1={x:mlrow(x,A1,B1,tape,olddeps) for x in B1}
        E2={x:mlrow(x,A2,B2,tape,olddeps) for x in B2}
        D1=olddeps|{edge(x,y) for x in B1 for y in A1}
        D2=olddeps|{edge(x,y) for x in B2 for y in A2}
        B1=sorted(B1,key=lambda x:(E1[x],x));B2=sorted(B2,key=lambda x:(E2[x],x))
        B1,c,k=refine(B1,len(B1),tape,rr,dependencies=D1);fresh_cost+=c;selected+=k
        B2,c,k=refine(B2,len(B2),tape,rr,dependencies=D2);fresh_cost+=c;selected+=k
        D1|={edge(x,y) for x,y in combinations(B1,2)}
        D2|={edge(x,y) for x,y in combinations(B2,2)}
        labels={}
        for j,x in enumerate(B1,1):labels[x]=j+mlrow(x,B2,B1,tape,D2)
        for j,x in enumerate(B2,1):labels[x]=j+mlrow(x,B1,B2,tape,D1)
        backbone=sorted(B,key=lambda x:(labels[x],x))
        Bpos={x:i+1 for i,x in enumerate(backbone)}
        maps=[]
        for T in (B1,B2):
            z=[0]+sorted(Bpos[x] for x in T)
            F=hull(z,14);maps.append(F)
            check(all(0<=F[j]-F[j-1]<=14 for j in range(1,len(F))),"physical coordinate envelope")
        finalkey={x:Q(j) for j,x in enumerate(backbone,1)}
        oldcounts={}
        for x in A1:
            k=mlrow(x,B2,A1,tape,D2);oldcounts[x]=maps[1][k];finalkey[x]=oldcounts[x]+Q(1,2)
        for x in A2:
            k=mlrow(x,B1,A2,tape,D1);oldcounts[x]=maps[0][k];finalkey[x]=oldcounts[x]+Q(1,2)
        out=sorted(A+B,key=lambda x:(finalkey[x],x))
        actualpos={x:j+1 for j,x in enumerate(sorted(A+B))}
        trueF=[0]+[actualpos[x] for x in sorted(B)]
        mapped={x:trueF[Bpos[x]] for x in B}
        mapped.update({x:trueF[oldcounts[x]] for x in A})
        check(all(mapped[x]<=mapped[y] for x,y in zip(out,out[1:])),"backbone monotone analysis map")
        check(sum(abs(mapped[x]-(i+1))**4 for i,x in enumerate(out))<=sum(abs(mapped[x]-actualpos[x])**4 for x in out),"backbone sorted-score pairing")
        check(sum(v**4 for v in dists(out).values())<=16*sum(abs(mapped[x]-actualpos[x])**4 for x in out),"backbone exact norm bound")
        mix(sum(dists(out).values()))
        S=out;olddeps={edge(x,y) for x,y in combinations(S,2)}
    check(sorted(S)==list(range(1,n+1)),"physical final permutation")
    return tape.calls,len(tape.seen),fresh_cost,selected

runs=[]
for n in (17,31,64,96):
    for p0 in (0,25,40,49):
        for i in range(2):runs.append(comp(n,p0,122204+i))
# Explicit deterministic refinement tapes at larger size and various epsilon,
# exercising the literal group permutations, not an asymptotic Monte Carlo experiment.
for n in (64,96):
    for p0 in (30,49):
        T=Tape(range(1,n+1),p0,442+n)
        S=list(range(1,n+1));random.Random(n).shuffle(S)
        L,c,k=refine(S,n,T,random.Random(n+1),R=3,eps=Q(1,100))
        check(sorted(L)==sorted(S),"literal standalone fresh pass")
        runs.append((T.calls,len(T.seen),c,k))
print(json.dumps({
 "scope":"Exact finite deterministic ingredient, dependency, and physical heterogeneous tape controls only; no empirical probability, time or asymptotic claim.",
 "checks":dict(sorted(C.items())),
 "total_exact_checks":sum(C.values()),
 "literal_four_bank_runs":32,
 "literal_standalone_fresh_passes":4,
 "physical_comparison_calls_including_repeats":sum(x[0] for x in runs),
 "physical_distinct_queried_edges":sum(x[1] for x in runs),
 "fresh_refinement_comparison_calls":sum(x[2] for x in runs),
 "selected_nonminimum_radii":sum(x[3] for x in runs),
 "fixture_trace_checksum_mod_2pow127_minus1":str(DIG)
},sort_keys=True,indent=2))
