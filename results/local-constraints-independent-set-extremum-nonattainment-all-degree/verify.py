#!/usr/bin/env python3
"""Finite exact controls for the graph construction and the counting identity."""
from collections import Counter, deque
from itertools import combinations
from fractions import Fraction
from math import comb
import json

checks = Counter()

def check(ok, label):
    assert ok, label
    checks[label] += 1

def edge(x,y):
    assert x != y
    return tuple(sorted((x,y)))

def block(d):
    # Core labels 0..d, ports d+1,d+2.
    if d<=5:
        A=set(range(d-2)); B=set(range(d-2,2*(d-2)))
        missing={edge(x,y) for x,y in zip(sorted(A),sorted(B))}
        p=list(range(d+3))
        for x,y in missing: p[x]=y; p[y]=x
    else:
        U=list(range(d-5)); AA=list(range(d-5,d-2)); BB=list(range(d-2,d+1))
        A=set(U+AA); B=set(U+BB)
        path=[AA[0]]+U+[BB[0]]
        missing={edge(x,y) for x,y in zip(path,path[1:])}|{edge(AA[i],BB[i]) for i in [1,2]}
        p=list(range(d+3))
        for x,y in zip(path,reversed(path)): p[x]=y
        for i in (1,2): p[AA[i]]=BB[i]; p[BB[i]]=AA[i]
    p[d+1]=d+2; p[d+2]=d+1
    E=set(combinations(range(d+1),2))-missing
    E |= {edge(x,d+1) for x in A}|{edge(x,d+2) for x in B}|{(d+1,d+2)}
    return E,A,B,missing,p

def adj(n,E):
    L=[set() for _ in range(n)]
    for x,y in E: L[x].add(y); L[y].add(x)
    return L

def ring(d,k):
    s=d+3; E=block(d)[0]
    return {edge(j*s+x,j*s+y) for j in range(k) for x,y in E}|{edge(j*s+d+2,((j+1)%k)*s+d+1) for j in range(k)}

def ball(L,x,R=6):
    S={x}; q=[x]
    for _ in range(R):
        q=list({y for z in q for y in L[z]}-S); S.update(q)
    return S

def induced(L,S):
    return {edge(x,y) for x in S for y in L[x]&S}

def parts(L):
    todo=set(range(len(L))); out=[]
    while todo:
        x=next(iter(todo)); q=[x]; C={x}
        while q:
            y=q.pop()
            for z in L[y]-C: C.add(z); q.append(z)
        out.append(frozenset(C)); todo-=C
    return set(out)

def add(a,b):
    s=[0]*max(len(a),len(b))
    for i,x in enumerate(a): s[i]+=x
    for i,x in enumerate(b): s[i]+=x
    while len(s)>1 and s[-1]==0:s.pop()
    return s

def mul(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): s[i+j]+=x*y
    while len(s)>1 and s[-1]==0:s.pop()
    return s

def times(a,c): return [c*x for x in a]

def powp(a,k):
    out=[1]
    for _ in range(k): out=mul(out,a)
    return out

def count_coeffs(n,E):
    # Enumerate literal independent vertex subsets without optimization or solver.
    L=adj(n,E); a=[0]*(n+1)
    def visit(available,k):
        a[k]+=1; checks['literal independent subsets']+=1
        for j in sorted(available):
            available.remove(j)
            visit(available-L[j],k+1)
    visit(set(range(n)),0)
    while len(a)>1 and not a[-1]:a.pop()
    return a

def match_count(k,j): return k*comb(k-j,j)//(k-j)

def ie(d,k):
    s=[1,d+3,d+4]; v=[0,1,3]; a=[0]
    for j in range(k//2+1):
        a=add(a,times(mul(powp(s,k-2*j),powp(v,2*j)),(-1)**j*match_count(k,j)))
    return a

def evalp(p,x): return sum(c*x**i for i,c in enumerate(p))

for d in range(3,41):
    s=d+3; E,A,B,missing,p=block(d); L=adj(s,E)
    check(len(missing)==d-2,'missing edge count')
    for x in range(s):
        check(len(L[x])==d-(x>d),'block literal degrees')
        check(p[p[x]]==x,'port swap involution')
    for x,y in combinations(range(s),2):
        check((edge(x,y) in E)==(edge(p[x],p[y]) in E),'port swap literal adjacency')
    C=set(range(d+1)); CE=induced(L,C)
    check(count_coeffs(d+1,CE)==[1,d+1,d-2],'core independent coefficients')
    for S in (C-A,C-B):
        check(len(S)==3 and len(induced(L,S))==3,'occupied port leaves clique')
    for k in (2,3,7,20,23):
        RE=ring(d,k); RL=adj(s*k,RE)
        for x in range(s*k):check(len(RL[x])==d,'ring literal degrees')
        TE={edge(x,y) for x,y in RE if RL[x]&RL[y]}; TL=adj(s*k,TE)
        if d>=4:
            expected={frozenset(range(j*s,(j+1)*s)) for j in range(k)}
            check(parts(TL)==expected,'actual triangle components')
        else:
            expected={frozenset(range(j*s,j*s+d+1)) for j in range(k)}|{frozenset([j*s+t]) for j in range(k) for t in (d+1,d+2)}
            check(parts(TL)==expected,'actual cubic diamond components')
            for j in range(k):
                ports={j*s+d+1,j*s+d+2}; core=set(range(j*s,j*s+d+1))
                ext={x for y in core for x in RL[y]-core}
                check(ext==ports,'actual cubic diamond attachments')
                for x in ports:
                    check(len(RL[x]&core)==1 and len(RL[x]&ports)==1,'actual cubic port pairing')
        for j in range(k):
            S=set(range(j*s,(j+1)*s))
            check(induced(RL,S)=={edge(j*s+x,j*s+y) for x,y in E},'induced block literal')
            check({(x,y) for x in S for y in RL[x]-S}=={(j*s+d+1,((j-1)%k)*s+d+2),(j*s+d+2,((j+1)%k)*s+d+1)},'exact outgoing edges')
        if k==23:
            R0=adj(s*20,ring(d,20))
            # Port labels in the root block and signed relative block offsets provide explicit rooted isomorphisms.
            for root in range(s):
                S=ball(RL,root); U0=ball(R0,root)
                def f(x):
                    j,t=divmod(x,s); j=j if j<=6 else j-k
                    check(-6<=j<=6,'ball offset range')
                    return (j%20)*s+t
                F={x:f(x) for x in S}
                check(set(F.values())==U0 and F[root]==root,'literal rooted ball vertices')
                check({edge(F[x],F[y]) for x,y in induced(RL,S)}==induced(R0,U0),'literal rooted ball edges')
                interior=ball(RL,root,5)
                for x in interior:check(RL[x]<=S,'full interior degree in ball')

for k in range(2,17):
    counts=Counter()
    for j in range(k//2+1):
        for ss in combinations(range(k),j):
            checks['literal event subsets']+=1
            S=set(ss)
            if not any((x+1)%k in S for x in S):counts[j]+=1
        check(counts[j]==match_count(k,j),'cyclic event coefficient')

samples={}
for d in range(3,9):
    for k in (2,3,4):
        p=count_coeffs(k*(d+3),ring(d,k)); q=ie(d,k)
        check(p==q,'physical ring polynomial equality')
        samples[f'{d},{k}']={'order':k*(d+3),'independent_coefficients':p}

# Scalar Newton identity additionally checked exactly, using the two formal roots' sum/product,
# over integer and rational fugacities. No floating-point evaluation.
for d in range(3,41):
    for lam in (Fraction(1,11),Fraction(1,2),Fraction(1),Fraction(2),Fraction(11)):
        u=1+(d+1)*lam+(d-2)*lam**2; v=lam*(1+3*lam); s=u+2*v; t=v*v
        check(s*s>s*s-4*t>0 and s>0,'positive distinct roots discriminant')
        m0,m1=Fraction(2),s
        for k in range(2,17):
            m0,m1=m1,s*m1-t*m0
            v0=sum((-t)**j*s**(k-2*j)*match_count(k,j) for j in range(k//2+1))
            check(m1==v0,'scalar root powers identity')
            check(m1>0,'positive enumerated weight')

print(json.dumps({'checks_by_kind':dict(sorted(checks.items())),'total_recorded_controls':sum(checks.values()),'physical_small_ring_samples':samples},indent=2,sort_keys=True))
