from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import comb, factorial
import json, random

counts=defaultdict(int)
# A literal switching map: each target avoiding the fixed edge has one inverse.
for n in (3,4):
    perms=list(permutations(range(n)))
    rng=random.Random(310+n)
    masks=[(1<<(n*n))-1]
    masks += [rng.getrandbits(n*n) for _ in range(1500)]
    for mask in masks:
        def allowed(i,j):return (mask>>(i*n+j))&1
        good=[p for p in perms if all(allowed(i,p[i]) for i in range(n))]
        if not good: continue
        for i,j in product(range(n),repeat=2):
            hits=[p for p in good if p[i]==j]
            misses={p for p in good if p[i]!=j}
            if not hits:continue
            outputs=set()
            deps=n-sum(allowed(i,v) for v in range(n))
            deqs=n-sum(allowed(u,j) for u in range(n))
            for p in hits:
                choices=0
                for u in range(n):
                    if u!=i and allowed(i,p[u]) and allowed(u,j):
                        t=list(p); t[i],t[u]=t[u],t[i]; t=tuple(t)
                        assert t in misses and t not in outputs
                        outputs.add(t); choices+=1
                assert choices>=max(0,n-1-deps-deqs)
                counts['individual_switching']+=1
            assert len(misses)>=len(hits)*max(0,n-1-deps-deqs)
            counts['switching_edge_bounds']+=1

# Group of two tiny permutations with explicitly adaptive queries,
# heavy revelations, negative deletions and exhaustion. Check that the
# posterior is exactly the product of the final surviving matching hosts.
sizes=(4,5); L=2
allp=[list(permutations(range(m))) for m in sizes]
def simulate(ps):
    revealed=[{} for _ in sizes]
    neg=[set() for _ in sizes]
    history=[]; last=0; rawneg=F(0); heavies=0; positive=0; exhausted=0
    def reveal(g,r):
        assert r not in revealed[g] and ps[g][r] not in revealed[g].values()
        revealed[g][r]=ps[g][r]
        history.append(('R',g,r,ps[g][r]))
    for step in range(11):
        g=(step+last)%2; m=sizes[g]; r=(2*step+last+g)%m; t=(step+last//2)%L
        ans=int(ps[g][r]%L==t)
        history.append(('Q',g,r,t,ans)); last=2*last+ans
        if r in revealed[g]: continue
        if ans:
            positive+=1; reveal(g,r)
        else:
            dead=set(revealed[g].values())
            new={(r,j) for j in range(m) if j not in dead and j%L==t}-neg[g]
            rawneg+=F(len(new),m); neg[g]|=new
        # Tiny fixture thresholds (>=2) make the decision tree nontrivial.
        while True:
            dead=set(revealed[g].values())
            rr=[i for i in range(m) if i not in revealed[g] and sum(a==i for a,b in neg[g])>=2]
            cc=[j for j in range(m) if j not in dead and sum(b==j for a,b in neg[g])>=2]
            if rr:
                heavies+=1;reveal(g,rr[0])
            elif cc:
                heavies+=1;reveal(g,ps[g].index(cc[0]))
            else:break
        if len(revealed[g])>m/2:
            for i in range(m):
                if i not in revealed[g]:
                    exhausted+=1;reveal(g,i)
    assert sum(map(len,revealed))==heavies+positive+exhausted
    assert exhausted<=heavies+positive
    assert heavies<=2*max(sizes)*rawneg
    sig=tuple(history)
    state=tuple((tuple(sorted(x.items())),tuple(sorted(y))) for x,y in zip(revealed,neg))
    return sig,state
outcomes={}
for ps in product(*allp):
    sig,state=simulate(ps)
    if sig not in outcomes: outcomes[sig]=[state,set()]
    assert outcomes[sig][0]==state
    outcomes[sig][1].add(ps)
    counts['literal_adaptive_inputs']+=1
for sig,(state,actual) in outcomes.items():
    expected=[]
    for g,(disclosed,negative) in enumerate(state):
        expected.append([p for p in allp[g] if all(p[i]==j for i,j in disclosed)
                         and all(p[i]!=j for i,j in negative)])
    assert set(product(*expected))==actual
    counts['posterior_leaves']+=1
    counts['posterior_completions']+=len(actual)

# For fixed remaining host, sequential deletion denominator telescopes exactly.
# Verify Bregman inequality as an integral-power comparison on each tiny graph.
for n in (2,3,4):
    pp=list(permutations(range(n))); rng=random.Random(n)
    for _ in range(800):
        host={(i,j) for i in range(n) for j in range(n)}
        good=pp; prob=F(1)
        edges=list(host);rng.shuffle(edges)
        for e in edges[:rng.randrange(n*n+1)]:
            nxt=[p for p in good if p[e[0]]!=e[1]]
            if not nxt:break
            prob*=F(len(nxt),len(good)); good=nxt; host.remove(e)
            assert prob==F(len(good),factorial(n))
            ds=[sum((i,j) in host for j in range(n)) for i in range(n)]
            pwr=factorial(n)
            rhs=1
            for d in ds: rhs*=factorial(d)**(pwr//d)
            assert len(good)**pwr<=rhs
            counts['deletion_and_bregman']+=1
for j in range(2,401):
    assert (j+1)**j>=factorial(j)*2**(j//2)
    counts['factorial_ratio']+=1

# Exact expander union upper on selected representative sizes,
# using the binomial rather than numerical logarithm expression.
for h,L,v in product((1,2,4,8,12,16,24,32),(1600,3200),(8,16,32,64)):
    N=h*L; d=L//100; fail=F(0)
    for e in range(1,min(h,v)+1):
        t=e*L//1600
        if t>=d:
            fail+=comb(v,e)*comb(N,t)*F(comb(t,d),comb(N,d))**e
        counts['expander_union_terms']+=1
    assert fail<1
    counts['expander_parameter_sets']+=1

# Graph masks and removal losses for arbitrary rectangular dimensions.
rng=random.Random(90210)
for _ in range(5000):
    m=rng.randrange(1,33); l=rng.randrange(1,33); h=rng.randrange(1,41)
    chosen={(i,j) for i in range(m) for j in range(l) if rng.random()<rng.random()}
    r=len(chosen)
    if not r:continue
    dr=[sum(i==a for a,b in chosen) for i in range(m)]
    dc=[sum(j==b for a,b in chosen) for j in range(l)]
    left=defaultdict(list);right=defaultdict(list)
    for i,j in chosen:
        if dr[i]**2<=4*r:left[i].append(j)
        elif dc[j]**2<=4*r:right[j].append(i)
    assert 4*(sum(map(len,left.values()))+sum(map(len,right.values())))>=3*r
    side=max((left,right),key=lambda d:sum(map(len,d.values())))
    kept=sum(min(h,len(elts)) for elts in side.values())
    if h*h>=r:assert 16*kept>=r
    else:assert (16*kept)**2>=h*h*r
    counts['orientation_trim']+=1
    N=rng.randrange(2,31)
    fs={(i,j) for i in range(N) for j in range(N) if rng.random()<.3}
    rr=set(rng.sample(range(N),rng.randrange(N+1)))
    cc=set(rng.sample(range(N),len(rr)))
    assert len(fs)-sum(i not in rr and j not in cc for i,j in fs)<=2*len(rr)*N
    counts['forbidden_mass_removals']+=1
    # Carrying exact category weights into coarse forbidden-mass bound.
    L=rng.randrange(1,N+1)
    cl=[sum(i%L==t for i in range(N)) for t in range(L)]
    assert all(2*L*x>=N and L*x<=2*N for x in cl)
    ss=set(rng.sample(range(L),rng.randrange(L+1)))
    assert 2*L*sum(cl[j] for j in ss)>=N*len(ss)
    counts['balanced_class_weights']+=1

# Backward charging and elementary resource optimization, exact integers.
for _ in range(20000):
    t=rng.randrange(1,60); L=rng.randrange(1,20); h=rng.randrange(1,15)
    u=[rng.randrange(2,25) for _ in range(t)]
    b=t
    while b:
        eligible=[a for a in range(b) if L*u[a]<=b-a]
        if not eligible:
            assert 2*L*sum(u[:b])>=b*(b+1)
            counts['reverse_prefix']+=1; break
        a=max(eligible); ell=b-a
        assert ell>=2 and 4*L*sum(u[a:b])>=ell*ell
        assert u[a]*L<=ell
        zz=F(ell,L)+F(ell**2,h*h*L*L)
        assert zz<=F(ell,L)+F(4*sum(u[a:b]),h*h*L)
        counts['reverse_full_intervals']+=1
        b=a
for n in (10**5,10**6,10**8,10**12):
    for mult in range(1,501):
        T=n*n*mult
        # Constants chosen only to check scaling; proof takes sufficiently small constants.
        x=F(n**3,100*T); h=x.numerator//x.denominator
        if h<1:continue
        L=n//(2*h)
        assert 1<=h<=n//100 and L>=50 and 4*h*L>=n
        assert 100*T*h<=n**3
        assert 200*T*h>=n**3
        counts['square_parameter_ledger']+=1

print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))
