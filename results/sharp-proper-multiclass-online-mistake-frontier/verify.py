#!/usr/bin/env python3
"""Physical exact finite controls of the universal fractional-rank theorem."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json, random

rng=random.Random(651924)
checks=Counter()
def check(v,key):
    assert v, key
    checks[key]+=1

class Class:
    def __init__(self,hs):
        self.hs=tuple(sorted(set(tuple(h) for h in hs)))
        self.n=len(self.hs)
        self.m=len(self.hs[0])
        self.full=(1<<self.n)-1
        self.K=max(len(set(h[x] for h in self.hs)) for x in range(self.m))
        self.fib=[{} for x in range(self.m)]
        for x in range(self.m):
            for i,h in enumerate(self.hs):
                self.fib[x][h[x]]=self.fib[x].get(h[x],0)|(1<<i)
    @lru_cache(None)
    def ids(self,v):
        return tuple(i for i in range(self.n) if v>>i&1)
    @lru_cache(None)
    def split(self,v,x):
        return tuple(sorted((y,u&v) for y,u in self.fib[x].items() if u&v))
    @lru_cache(None)
    def rank(self,v):
        if not v: return -1
        best=0
        for x in range(self.m):
            parts=self.split(v,x)
            if len(parts)>1:
                ranks=sorted((self.rank(u) for y,u in parts),reverse=True)
                best=max(best,1+ranks[1])
        return best
    @lru_cache(None)
    def soa(self,v,x):
        return max(self.split(v,x),key=lambda p:(self.rank(p[1]),-p[0]))[0]
    def mismatch(self,v,i,x):
        return self.hs[i][x]!=self.soa(v,x)

def allsubs(n):
    return [tuple(i for i in range(n) if v>>i&1) for v in range(1,1<<n)]
def product_class(groups):
    return Class(tuple(sum(parts,()) for parts in product(*[g.hs for g in groups])))
def singleton(n):
    return Class([[int(i==x) for x in range(n)] for i in range(n)])
def subset_class(n):
    return Class([[0 if (S>>i&1) else i+1 for S in range(1<<n)] for i in range(n)])

def rank_and_paths(C):
    for v in range(1,C.full+1):
        r=C.rank(v)
        if r==0: check(len(C.ids(v))==1,'zero_rank_singleton')
        for x in range(C.m):
            s=C.soa(v,x)
            for y,u in C.split(v,x):
                check(C.rank(u)<=r,'restriction_rank')
                if y!=s: check(C.rank(u)<r,'non_SOA_child_rank')
    for depth in (1,2,3,4,5,6):
        for trial in range(4):
            X=[rng.randrange(C.m) for i in range((1<<depth)-1)]
            for V in [C.full]+[rng.randint(1,C.full) for a in range(2)]:
                r=C.rank(V); records={}; paths=set()
                for h in C.ids(V):
                    v=V; node=0; rec=[]; bits=[]
                    for t in range(depth):
                        x=X[node]; y=C.hs[h][x]
                        b=int(y!=C.soa(V,x)); bits.append(b)
                        if y!=C.soa(v,x):
                            labels=[z for z,u in C.split(V,x)]
                            rec.append((t,labels.index(y)))
                        v=dict(C.split(v,x))[y]
                        node=2*node+1+b
                    check(len(rec)<=r,'encoded_mistake_budget')
                    key=tuple(rec); path=tuple(bits)
                    if key in records: check(records[key]==path,'record_path_unique')
                    records[key]=path; paths.add(path)
                    # Literal decoder uses only the mistake record and instance tree.
                    v=V; node=0; decoded=[]; R=dict(rec)
                    for t in range(depth):
                        x=X[node]; labels=[z for z,u in C.split(V,x)]
                        y=labels[R[t]] if t in R else C.soa(v,x)
                        bit=int(y!=C.soa(V,x)); decoded.append(bit)
                        node=2*node+1+bit; v=dict(C.split(v,x))[y]
                    check(tuple(decoded)==path,'literal_path_decode')
                check(len(paths)<=sum(comb(depth,j)*C.K**j for j in range(min(r,depth)+1)),'binary_path_count')

def solve_linear(A,b):
    M=[[F(v) for v in row]+[F(z)] for row,z in zip(A,b)]
    n=len(M)
    for k in range(n):
        r=next((i for i in range(k,n) if M[i][k]),None)
        if r is None: return None
        M[k],M[r]=M[r],M[k]; a=M[k][k]; M[k]=[v/a for v in M[k]]
        for i in range(n):
            if i!=k and M[i][k]:
                a=M[i][k]; M[i]=[x-a*y for x,y in zip(M[i],M[k])]
    return tuple(row[-1] for row in M)

def feasible_vertex(n,ineq):
    # Probability simplex plus supplied a dot p <= b constraints.
    cons=list(ineq)+[(tuple(-int(i==j) for j in range(n)),0) for i in range(n)]
    for subset in combinations(cons,n-1):
        sol=solve_linear([(1,)*n]+[a for a,b in subset],[1]+[b for a,b in subset])
        if sol is not None and all(sum(x*y for x,y in zip(a,sol))<=b for a,b in cons):
            return sol
    return None

def probability_support(vec):
    return tuple((i,p) for i,p in enumerate(vec) if p)

def uniform_candidates(n):
    yield tuple(F(1,n) for i in range(n))
    if n<=8:
        for S in allsubs(n):
            if len(S)!=n: yield tuple(F(int(i in S),len(S)) for i in range(n))

def chooser(C,eps):
    @lru_cache(None)
    def choose(V):
        ids=C.ids(V)
        D=tuple(tuple(int(C.mismatch(V,h,x)) for x in range(C.m)) for h in ids)
        J=tuple(zip(*D))
        def goodP(p): return all(sum(x*y for x,y in zip(p,row))<=eps for row in J)
        def goodQ(q): return all(sum(x*y for x,y in zip(q,row))>=eps/2 for row in D)
        for p in uniform_candidates(len(ids)):
            if goodP(p): return ('P',tuple((ids[i],a) for i,a in probability_support(p)))
        # Every valid Q can be used, even if a different approximator P exists.
        # The proof allows this harmless extra splitting because rank decreases.
        for q in uniform_candidates(C.m):
            if goodQ(q): return ('Q',probability_support(q))
        p=feasible_vertex(len(ids),[(row,eps) for row in J])
        if p is not None:
            check(goodP(p),'exact_primal_vertex')
            return ('P',tuple((ids[i],a) for i,a in probability_support(p)))
        q=feasible_vertex(C.m,[(tuple(-x for x in row),-eps/2) for row in D])
        check(q is not None and goodQ(q),'exact_dual_vertex')
        return ('Q',probability_support(q))
    return choose

def run_policy(C,eps,contexts,target):
    d=C.rank(C.full); K=max(2,C.K); delta=eps/(2*(K-1)); gamma=delta/2
    choose=chooser(C,eps)
    W={C.full:F(1)}
    def adjusted(W):
        return sum(w*gamma**(-(d-C.rank(v))) for v,w in W.items() if v>>target&1)
    for t,x in enumerate(contexts,1):
        y=C.hs[target][x]; prev=sum(W.values()); oldG=adjusted(W)
        # Work down by rank. Identical weighted leaves may be added together.
        done=defaultdict(F)
        while W:
            V=max(W,key=lambda v:C.rank(v)); w=W.pop(V); r=C.rank(V)
            typ,P=choose(V)
            check(sum(a for i,a in P)==1 and all(a>0 for i,a in P),'finite_support_probability')
            if typ=='P':
                for z in range(C.m):
                    check(sum(a for i,a in P if C.mismatch(V,i,z))<=eps,'actual_proper_approximation')
                done[V]+=w
            else:
                local=defaultdict(F)
                for z,q in P:
                    check(0<=z<C.m,'actual_Q_domain')
                    for label,U in C.split(V,z):
                        if label!=C.soa(V,z):
                            check(C.rank(U)<r,'physical_fractional_split_rank')
                            local[U]+=w*q/(K-1)
                check(sum(local.values())<=w,'physical_split_total_mass')
                for i in C.ids(V):
                    check(sum(a for U,a in local.items() if U>>i&1)>=delta*w,'each_comparator_fractional_mass')
                if V>>target&1:
                    check(adjusted(local)>=2*w*gamma**(-(d-r)),'physical_adjusted_split')
                for U,a in local.items(): W[U]=W.get(U,F(0))+a
        W=dict(done); pre=sum(W.values()); G=adjusted(W)
        check(pre<=prev and G>=oldG,'all_splits_weight_invariant')
        actual=F(0); surrogate=F(0); nextW=defaultdict(F)
        for V,w in W.items():
            typ,P=choose(V); assert typ=='P'
            ell=eps if y==C.soa(V,x) else F(1)
            err=sum(a for i,a in P if C.hs[i][x]!=y)
            check(err<=ell,'physical_proper_loss_dominated')
            actual+=w*err/pre; surplus=w*ell/pre; surrogate+=surplus
            U=dict(C.split(V,x)).get(y,0)
            if U: nextW[U]+=w*(1-ell/2)
        W=dict(nextW); after=sum(W.values())
        check(actual<=surrogate,'mixture_loss')
        check(after<=pre*(1-surrogate/2),'literal_live_weight_update')
        check(adjusted(W)>=(1-eps/2)*G,'actual_adjusted_round')
        check(adjusted(W)>=(1-eps/2)**t,'actual_adjusted_prefix')
        check(after>=gamma**d*(1-eps/2)**t,'complete_mass_lower')

classes=[]
for n in range(2,7):
    C=singleton(n); check(C.rank(C.full)==1,'singleton_rank'); classes.append(C)
    C=subset_class(n); check(C.rank(C.full)==1,'finite_label_subset_rank'); classes.append(C)
for i in range(45):
    K=rng.randrange(2,6); m=rng.randrange(1,6); n=rng.randrange(2,8)
    C=Class([[rng.randrange(K) for x in range(m)] for h in range(n)])
    classes.append(C)
for C in classes:
    rank_and_paths(C)
    if C.m<=10:
        for eps in (F(1,2),F(1,3),F(1,5),F(1,8)):
            for t in range(3):
                run_policy(C,eps,[rng.randrange(C.m) for i in range(2+rng.randrange(7))],rng.randrange(C.n))

for d in (1,2,3,4):
    for n in (2,3):
        C=product_class([singleton(n)]*d)
        check(C.rank(C.full)==d,'product_rank')
        if n**d<=27:
            for eps in (F(1,2),F(1,4),F(1,7)):
                run_policy(C,eps,[rng.randrange(C.m) for i in range(9)],rng.randrange(C.n))
        C=product_class([subset_class(n)]*d)
        check(C.rank(C.full)==d,'multiclass_product_rank')
        if n**d<=9:
            for eps in (F(1,2),F(1,4),F(1,7)):
                run_policy(C,eps,[rng.randrange(C.m) for i in range(8)],rng.randrange(C.n))

def distribution(n):
    w=[rng.randint(0,100) for _ in range(n)]
    if not sum(w): w[0]=1
    return [F(x,sum(w)) for x in w]

# Lower: actual finite-alphabet half-selection, including mass on excluded members.
for M in range(2,45):
    for trial in range(30):
        U=set(range(M)); rounds=0
        while len(U)>1:
            p=distribution(M)
            S=set(sorted(U,key=lambda i:(p[i],i))[:len(U)//2])
            loss=sum(p[i] for i in range(M) if i not in S)
            check(loss>=F(1,2),'subset_half_selection_loss')
            check(S and S<=U,'subset_selection_realizable')
            U=S; rounds+=1
        check(rounds==M.bit_length()-1,'subset_selection_depth')

# Lower: singleton elimination or repetition, allowing inconsistent mass.
for T in range(1,120):
    n=max(2,int(T**.5))
    for trial in range(30):
        U=set(range(n)); cumulative=F(0); removed=F(0); repeats=0
        tape=[]
        for t in range(T):
            if len(U)==1: break
            p=distribution(n)
            if sum(p[i] for i in U)>=F(1,2):
                size=len(U); x=max(U,key=lambda i:p[i]); U.remove(x)
                check(p[x]>=F(1,2*size),'singleton_elimination_loss')
                removed+=p[x]
            else:
                x=max(set(range(n))-U,key=lambda i:p[i]); repeats+=1
                check(p[x]>=F(1,2*n),'singleton_repeat_loss')
            cumulative+=p[x]; tape.append(x)
            check(U and not set(tape)&U,'singleton_tape_realizable')
        if len(U)==1:
            check(removed>=sum(F(1,2*j) for j in range(2,n+1)),'literal_harmonic_mistakes')
        else:
            check(repeats>=max(0,T-(n-2)) and cumulative>=F(repeats,2*n),'literal_repetition_total')

# Infinite-label obstruction restricted to finite support for each round.
for T in range(1,50):
    contexts=[]
    for t in range(T):
        S=[frozenset(rng.sample(range(3*T+10),rng.randrange(0,min(19,3*T+11)))) for _ in range(10)]
        S=list(set(S)); p=distribution(len(S))
        union=set().union(*S,*[set(contexts)])
        x=next(i for i in range(1,10*T+101) if i not in union)
        check(sum(p[i] for i,s in enumerate(S) if x not in s)==1,'infinite_label_finite_support_loss')
        contexts.append(x)
    target=set(contexts)
    check(all(x in target for x in contexts),'single_target_realizes_entire_tape')

print(json.dumps({'checks':dict(sorted(checks.items())),'total':sum(checks.values()),
                  'seed':651924,'status':'PASS'},sort_keys=True,indent=2))
