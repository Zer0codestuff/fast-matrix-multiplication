
from itertools import product, permutations, combinations
from collections import Counter
import json, random
from fractions import Fraction

counts = Counter()

def greedy_end(w, p, start=0, stop=None):
    if stop is None:
        stop=len(w)
    at=start
    for x in p:
        while at<stop and w[at]!=x:
            at+=1
        if at==stop:
            return None
        at+=1
    return at

def check(w,n,t,H,A):
    aset=set(A); alpha_set=set(range(n))-aset
    R=t+H
    c=Counter(w[t:R])
    k=len(A)
    if any(c[x]>=k for x in A):
        return
    counts['window_banks']+=1
    last={x:-1 for x in alpha_set}
    for l,x in enumerate(w[:t]):
        if x in last:
            last[x]=l
    j=min(alpha_set,key=lambda x:(last[x],x))
    B=tuple(sorted(alpha_set-{j}))
    v=tuple(x for l,x in enumerate(w) if not t<=l<R and x in B)
    removed=len(w)-len(v)
    assert removed>=H+sum(w.count(x) for x in A)-k*(k-1)
    counts['deletion_ledger']+=1
    for pi in permutations(B):
        counts['residual_permutations']+=1
        if greedy_end(v,pi) is not None:
            continue
        counts['constructed_missing_witness']+=1
        u=0
        while u<len(pi) and greedy_end(w,pi[:u+1],0,t) is not None:
            u+=1
        prefix=pi[:u]
        beta=pi[u:]
        assert beta
        p=greedy_end(w,prefix,0,t)
        assert p is not None
        q=greedy_end(w,(j,),p)
        order=[]
        avail=set(A)
        while avail:
            candidates={x:greedy_end(w,(x,),q) if q is not None else None for x in avail}
            x=max(avail,key=lambda x:(len(w)+1 if candidates[x] is None else candidates[x],x))
            order.append(x)
            avail.remove(x)
            q=candidates[x]
        assert q is None or q>R
        assert greedy_end(w,prefix+(j,)+tuple(order)+beta) is None

def all_banks(n):
    return [A for k in range(1,n) for A in combinations(range(n),k)]

for n,Lmax in [(2,6),(3,7)]:
    banks=all_banks(n)
    for L in range(1,Lmax+1):
        for w in product(range(n),repeat=L):
            counts['exhaustive_words']+=1
            for t in range(L):
                for H in range(1,L-t+1):
                    for A in banks:
                        check(w,n,t,H,A)

rng=random.Random(49219)
for n in range(4,8):
    banks=all_banks(n)
    for rep in range(180):
        if rep%2:
            blocks=[]
            for _ in range(n):
                b=list(range(n)); rng.shuffle(b); blocks+=b
            w=tuple(blocks)
        else:
            w=tuple(rng.randrange(n) for _ in range(rng.randrange(n,n*n+1)))
        counts['sampled_words']+=1
        for _ in range(100):
            t=rng.randrange(len(w)); H=rng.randrange(1,len(w)-t+1)
            check(w,n,t,H,rng.choice(banks))

# Literal window-count average identities, independent of universality.
for n in range(2,8):
    for rep in range(50):
        w=tuple(rng.randrange(n) for _ in range(rng.randrange(n,4*n+1)))
        L=len(w)
        for H in range(1,L+1):
            sums=[sum(w[t:t+H].count(x) for t in range(L-H+1)) for x in range(n)]
            for x in range(n):
                assert sums[x]<=H*w.count(x)
                counts['window_count_average']+=1
            for K in range(1,2*n):
                ki=[rng.randrange(K+1) for _ in range(n)]
                for t in range(L-H+1):
                    ri=[w[t:t+H].count(x) for x in range(n)]
                    lhs=sum(sum(ri[x]<k<=ki[x] for x in range(n)) for k in range(1,K+1))
                    rhs=sum(max(0,ki[x]-ri[x]) for x in range(n))
                    assert lhs==rhs
                    counts['integer_layer_identity']+=1

# Exact constant ledger, perfect-square n (D then integral).
C=10000; B=4096
for s in [2*C+1, 20011, 25000, 30000, 50000, 10**5,10**6,10**8,10**12]:
    n=s*s; D=C*s
    assert 2*D<n
    H=(B*n*n+D-1)//D
    L=n*n-n-D*n
    P=L-H+1
    K=8*H//n
    assert 0<H<L
    assert 16*(K+1)<n
    assert Fraction(n+H,D*n)<=Fraction(3,128)
    assert Fraction(K*(K-1),2)<Fraction(47*n,5)
    counts['constant_ledgers']+=6
    fmax=5*n//4
    fs={0,1,n//2,n-D//2,n,n+D//2,fmax}
    fs.update(rng.randrange(fmax+1) for _ in range(500))
    for f in fs:
        d=2*n-f-Fraction(5*D,4)
        assert Fraction(n,8)<=d<=2*n
        assert P-f*d>=Fraction(D*n,32)
        ki=int(Fraction(H-2*n,d))
        assert 0<=ki<=K
        drift=ki-Fraction(H*f,P)
        assert drift>=47
        counts['frequency_arithmetic']+=4
        if ki:
            for k in [1,ki,(ki+1)//2]:
                assert H+k*f-k*(k-1)>=2*n*(k+1)-Fraction(5*D*k,4)-k*(k-1)
                # (3/2)*sqrt(n-k-1) >= (5/4)*sqrt(n) by exact squares.
                assert 36*(n-k-1)>=25*n
                assert (k+1)**2-k*(k-1)>0
                counts['induction_arithmetic']+=3
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))

