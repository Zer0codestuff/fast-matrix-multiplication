#!/usr/bin/env python3
# Exact finite checks of the physical collision and tensor identities.
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import json, random
rng=random.Random(2612271418)
ct=Counter()
def inc(a,i,d):
    b=list(a);b[i]+=d;return tuple(b)
def clean(a):return {k:v for k,v in a.items() if v}
def step(z,i,j):
    # no general-purpose matrix routines needed in the ladder fixture
    return inc(z,i,1) if i==j else inc(inc(z,i,1),j,-1)

# Unnormalized Fock monomial basis: creation coefficient 1, annihilation
# coefficient occupation. Literal products compare the two swap identities.
for m,n in [(1,2),(2,2),(2,3),(3,2),(3,3)]:
    N=m*n
    for occ in product(range(3),repeat=N):
        if sum(occ)>3:continue
        for e in range(n):
            a=defaultdict(int);b=defaultdict(int)
            # T_+ followed by adjoint T_+^*: actual creation then annihilation.
            for i in range(m):
                u=inc(occ,i*n+e,1)
                for j in range(n):
                    if u[i*n+j]:
                        v=inc(u,i*n+j,-1)
                        a[j,v]+=u[i*n+j]
            b[e,occ]+=m
            for i in range(m):
                for j in range(n):
                    if occ[i*n+j]:
                        v=inc(inc(occ,i*n+j,-1),i*n+e,1)
                        b[j,v]+=occ[i*n+j]
            assert clean(a)==clean(b)
            ct['literal_gaussian_column_swap_identities']+=1
        for e in range(m):
            a=defaultdict(int);b=defaultdict(int)
            # T_-^* followed by T_-: actual creation then annihilation.
            for j in range(n):
                u=inc(occ,e*n+j,1)
                for i in range(m):
                    if u[i*n+j]:
                        a[i,inc(u,i*n+j,-1)]+=u[i*n+j]
            b[e,occ]+=n
            for j in range(n):
                for i in range(m):
                    if occ[i*n+j]:
                        v=inc(inc(occ,i*n+j,-1),e*n+j,1)
                        b[i,v]+=occ[i*n+j]
            assert clean(a)==clean(b)
            ct['literal_gaussian_row_swap_identities']+=1

# Exact three-state multiplication in rational basis 1,xi,xi²-p.
# Verify literal vacuum paths against direct enumeration of projected matrices.
def coeffs(p,level):
    if level==0:return [(1,F(1))]
    if level==1:return [(0,p),(2,F(1))]
    return [(1,1-p)]
def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(A):return list(map(list,zip(*A)))
for U,V in [([[F(3,5)],[F(4,5)]],[[F(5,13)],[F(12,13)]]),
            ([[F(3,5),0],[F(4,5),0],[0,1]],[[1,0],[0,1]]),
            ([[1,0],[0,1]],[[F(3,5),0],[F(4,5),0],[0,1]])]:
    m,n=len(U),len(V);a,b=len(U[0]),len(V[0]);d=a+b
    assert matmul(transpose(U),U)==eye(a)
    assert matmul(transpose(V),V)==eye(b)
    for mask in ([(i,j) for i in range(m) for j in range(n)],
                 [(i,j) for i in range(m) for j in range(n) if (i+j)%2==0]):
        N=len(mask)
        A=[]
        for i,j in mask:
            Z=[[F(0) for _ in range(d)] for _ in range(d)]
            for x in range(a):
                for y in range(b):
                    Z[x][a+y]=Z[a+y][x]=U[i][x]*V[j][y]
            A.append(Z)
        for p in (F(1,5),F(2,7)):
            for q in (1,2,3):
                if N>=6 and q==3:continue
                total=F(0)
                for ext in range(d):
                    bank={(ext,(0,)*N):F(1)}
                    for _ in range(2*q):
                        nxt=defaultdict(F)
                        for (x,z),v in bank.items():
                            for e,M in enumerate(A):
                                for y in range(d):
                                    if not M[y][x]:continue
                                    for level,c in coeffs(p,z[e]):
                                        zz=list(z);zz[e]=level
                                        nxt[y,tuple(zz)]+=v*M[y][x]*c
                                        ct['literal_three_state_path_cells']+=1
                        bank=clean(nxt)
                    total+=bank.get((ext,(0,)*N),0)
                direct=F(0)
                for word in product((-1,0,1),repeat=N):
                    w=F(1)
                    for x in word:w*=p/2 if x else 1-p
                    H=[[sum(x*M[i][j] for x,M in zip(word,A)) for j in range(d)] for i in range(d)]
                    R=eye(d)
                    for _ in range(2*q):R=matmul(R,H)
                    direct+=w*sum(R[i][i] for i in range(d))
                    ct['literal_projected_dilation_samples']+=1
                assert direct==total
                ct['exact_projected_moment_identities']+=1

# Online capped clique edge-coloring: check every history and new bucket,
# actual matching property, no loss when cap not reached.
def color(word,M,b):
    buckets=[[] for _ in range(b)];used=[set() for _ in word];edges={}
    for j,h in enumerate(word):
        if len(buckets[h])>=M:continue
        for i in buckets[h]:
            c=next(c for c in range(2*M) if c not in used[i] and c not in used[j])
            used[i].add(c);used[j].add(c);edges[i,j]=c
        buckets[h].append(j)
    return edges
for b,M,N in [(2,2,5),(3,2,5),(3,3,5),(4,2,4)]:
    for word in product(range(b),repeat=N):
        edges=color(word,M,b)
        assert all(word[i]==word[j] for i,j in edges)
        for c in range(2*M):
            E=[e for e,v in edges.items() if v==c]
            assert len(set(x for e in E for x in e))==2*len(E)
        if max(word.count(h) for h in range(b))<=M:
            assert set(edges)=={(i,j) for i,j in combinations(range(N),2) if word[i]==word[j]}
        ct['literal_online_coloring_histories']+=1
    for hist in product(range(b),repeat=N-1):
        for c in range(2*M):
            hits=Counter()
            for h in range(b):
                E=color(hist+(h,),M,b)
                partners=[i for (i,j),v in E.items() if j==N-1 and v==c]
                assert len(partners)<=1
                hits.update(partners)
            assert all(v<=1 for v in hits.values())
            ct['literal_conditional_partner_probability_cells']+=1

# Independent singleton activation coupling, exact conditional mean = selector.
for N in range(1,5):
    for b in (4*N,4*N+3,8*N):
        p=F(2,b);single=p*(1-p)**(N-1)
        assert single>=F(1,b)
        for degrees in product((0,1,2),repeat=N):
            target=[F(v,2*b) for v in degrees]
            mass=Counter();mean=defaultdict(lambda:[F(0)]*N)
            zero=(0,)*N
            def record(key,word,w):
                mass[key]+=w
                for i,x in enumerate(word):mean[key][i]+=w*x
            for word in product((-1,0,1),repeat=N):
                w=F(1)
                for x in word:w*=p/2 if x else 1-p
                idx=[i for i,x in enumerate(word) if x]
                if len(idx)==1:
                    t=target[idx[0]]/single
                    record(word,word,w*t);record(zero,word,w*(1-t))
                else:record(zero,word,w)
            for key,wt in mass.items():
                assert mean[key]==[wt*x for x in key]
                if key!=zero:
                    idx=next(i for i,x in enumerate(key) if x)
                    assert wt==target[idx]/2
                ct['exact_singleton_conditional_mean_cells']+=1
            assert sum(mass.values())==1

# Literal one-row heavy hops from each occupied level to the other.
# Parseval frame of repeated coordinate rows scaled by 1/t, exact rational.
for d,t in [(1,2),(2,2),(1,3)]:
    us=[tuple(F(j==i,t) for j in range(d)) for i in range(d) for _ in range(t*t)]
    N=len(us);tau=F(1,t*t)
    for ell in (1,2,3,4):
        patterns=[z for z in product(range(3),repeat=N) if sum(z)==ell]
        for a,b in [(1,2),(2,1)]:
            for rep in range(3):
                inputs={z:[F(rng.randrange(-3,4),7) for _ in range(d)] for z in patterns}
                output=defaultdict(F)
                for z,x in inputs.items():
                    for i,u in enumerate(us):
                        if z[i]==a:
                            output[inc(z,i,b-a)]+=sum(v*w for v,w in zip(x,u))
                sqin=sum(sum(v*v for v in x) for x in inputs.values())
                sqout=sum(v*v for v in output.values())
                for z in output:assert z.count(b)<=ell
                assert sqout<=tau*ell*ell*sqin
                ct['literal_low_leverage_heavy_hop_guards']+=1

for s in range(1,31):
    for b in (10,30,100):
        p=F(2,b)
        for J in range(2,7):
            v=sum(c*comb(s,c)*p**c*(1-p)**(s-c) for c in range(J,s+1))
            assert v<=J*(s*p)**J
            ct['exact_rare_entry_second_moment_guards']+=1

print(json.dumps(dict(sorted(ct.items())),indent=2,sort_keys=True))
