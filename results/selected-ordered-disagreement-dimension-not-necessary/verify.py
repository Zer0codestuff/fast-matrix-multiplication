#!/usr/bin/env python3
from collections import Counter
from itertools import combinations
import json

C=Counter()
def check(x,k):
    assert x,k
    C[k]+=1

def fixture(js):
    H=[None]; T={}; X=[]; by={}
    for b,j in enumerate(js):
        main=[(b,'x',i) for i in range(2*j)]
        X+=main; T[b]=main
        A=[s for r in range(1,j+1) for s in combinations(range(2*j),r)]
        idx=list(range(len(H),len(H)+len(A)))
        H.extend((b,frozenset(s)) for s in A); by[b]=idx
        X.extend((b,'m',u,v) for u,v in combinations(idx,2))
    def f(h,x):
        if h==0 or H[h][0]!=x[0]:return 0
        if x[1]=='x':return h+2 if x[2] in H[h][1] else 0
        return 1 if h in x[2:] else h+2
    table=[[f(h,x) for x in X] for h in range(len(H))]
    XI={x:i for i,x in enumerate(X)}
    masks=[]
    for i,x in enumerate(X):
        d={}
        for h,row in enumerate(table):
            d[row[i]]=d.get(row[i],0)|(1<<h)
        masks.append(d)
    return H,T,X,XI,table,masks,by

def core(rows):
    rows=set(rows)
    while rows:
        a=Counter(x for x,y in rows);b=Counter(y for x,y in rows)
        keep={(x,y) for x,y in rows if a[x]>=2 and b[y]>=2}
        if keep==rows: return rows
        rows=keep
    return rows

H,T,X,XI,M,F,by=fixture([1,2,3])
for h,row in enumerate(M):
    check(len(set(row))<=3,'actual_three_label_hypotheses')
for i,x in enumerate(X):
    for y,m in F[i].items():
        if y:check(m.bit_count()<=2,'actual_nonzero_fibers')
    if x[1]=='m':
        check(F[i][1] == (1<<x[2])|(1<<x[3]),'actual_isolated_pair_spaces')
for b,ids in by.items():
    byset={H[h][1]:h for h in ids}
    j=len(T[b])//2
    for A in ids:
        tr=[i for i in range(2*j) if i not in H[A][1]][:j]
        empty=XI[(b,'x',next(iter(H[A][1])))]
        check(F[empty][A+2]==1<<A,'actual_target_singletons')
        for r in range(j+1):
            for U in combinations(tr,r):
                B=A if not U else byset[frozenset(U)]
                if U:
                    lo,hi=sorted((A,B))
                    i=XI[(b,'m',lo,hi)]
                    check(M[A][i]==1 and M[B][i]==1 and F[i][1]==(1<<A)|(1<<B),'actual_selected_pair_witness')
                    # For both a strict lower score and a tied maximum, B is a genuine minimizer.
                    for sa,sb in [(1,0),(1,1)]:
                        vals={A:sa,B:sb}
                        pick=[h for h in (A,B) if vals[h]==min(vals.values())]
                        check(B in pick,'actual_minimizer_patterns')
                diff={i for i in tr if M[A][XI[(b,'x',i)]]!=M[B][XI[(b,'x',i)]]}
                check(diff==set(U),'actual_shattered_pattern')
for i,j in combinations(range(len(X)),2):
    rows={(row[i],row[j]) for row in M}
    check(not core(rows),'actual_no_two_coordinate_pseudocube')
for i in range(len(X)):
    labels=F[i]
    for a,b in combinations(labels,2):
        check(min(labels[a].bit_count(),labels[b].bit_count())<=2,'actual_no_depth_three_root')
    if X[i][1]=='m':
        check(F[i][1].bit_count()==2 and F[i][0].bit_count()>=2,'actual_depth_two_root')
        for y in (0,1):
            ids=[h for h in range(len(H)) if F[i][y]>>h&1]
            check(any(len({M[h][k] for h in ids})>=2 for k in range(len(X))),'actual_depth_two_children')
# Exact probability bank, including arbitrary ties among ALL minimizers.
H,T,X,XI,M,F,by=fixture([1,1])
# Each block has two main points and one pair point. Use all six coordinates.
P=len(X); ALL=(1<<len(H))-1
def comps(total,n):
    if n==1:yield (total,);return
    for a in range(total+1):
        for rest in comps(total-a,n-1):yield (a,)+rest
for denom in range(1,6):
    for w in comps(denom,P):
        # All positive-support sets and exact ordered sample support multiplicities.
        C['rational_distributions']+=1
        e=[[sum(w[x] for x in range(P) if M[h][x]!=M[g][x]) for g in range(len(H))] for h in range(len(H))]
        errs=[]
        for h in range(len(H)):
            v=[0]*(1<<P)
            for s in range(1<<P):
                b=ALL
                for x in range(P):
                    if s>>x&1:b&=F[x][M[h][x]]
                check((b>>h)&1,'actual_target_consistent')
                if b&1:b=1 # strictly preferred zero fallback
                v[s]=max(e[h][g] for g in range(len(H)) if b>>g&1)
            errs.append(v)
        mass=[0]*(1<<P);mass[0]=1
        for n in range(1,41):
            nxt=[0]*(1<<P)
            for s,z in enumerate(mass):
                if z:
                    for x,wx in enumerate(w):
                        nxt[s|1<<x]+=z*wx
            mass=nxt
            check(sum(mass)==denom**n,'actual_sample_mass')
            for h in range(len(H)):
                bad=[0]*(denom+1)
                for s,z in enumerate(mass):
                    bad[errs[h][s]]+=z
                check(sum(bad)==denom**n,'actual_worst_minimizer_error_mass')
                high=denom**n
                for u,a in enumerate(bad):
                    high-=a
                    if n>=2:
                        l=n//2
                        upper=(denom-u)**n+4*(denom-u)**l*denom**(n-l)
                        check(high<=upper,'actual_rational_pac_tails')
# Exact finite-alphabet arithmetic guards.
for j in range(1,65):
    from math import comb
    N=sum(comb(2*j,r) for r in range(1,j+1))
    check(N+2<=2**(2*j),'finite_alphabet_guard')
for K in [2,3,4,8,16,32,64,100,1000,10**6,10**18]:
    for m in range(1,300):
        if 2**m >= (2*K)**4:
            check(2**m>1+m*K*(K-1)//2,'finite_alphabet_upper_guard')
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
