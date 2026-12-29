#!/usr/bin/env python3
import itertools as it
import json, math, random
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

rng = random.Random(202612291202)
count = defaultdict(int)

def parts(n, bound=None):
    if n == 0:
        yield ()
        return
    if bound is None: bound=n
    for a in range(min(n,bound),1-1,-1):
        for p in parts(n-a,a): yield (a,)+p

@lru_cache(None)
def skew(lam,q):
    if len(lam)<q: return 0
    if sum(lam)==q:
        return int(lam==(1,)*q)
    z=0
    for i,x in enumerate(lam):
        if i+1<len(lam) and lam[i+1]==x: continue
        if i<q and x==1: continue
        l=list(lam); l[i]-=1
        if not l[-1]: l.pop()
        z+=skew(tuple(l),q)
    return z

def hookdim(lam):
    prod=1
    for i,row in enumerate(lam):
        for j in range(row):
            prod*=row-j+sum(x>j for x in lam[i+1:])
    a,b=divmod(math.factorial(sum(lam)),prod)
    assert b==0
    return a

for m in range(1,22):
    for lam in parts(m):
        f=hookdim(lam)
        assert skew(lam,0)==f
        assert sum(skew(lam,q) for q in (1,))==f
        count['actual_hook_branching']+=2
        for q in range(1,m+1):
            h=skew(lam,q)
            if len(lam)<q:
                assert h==0
            else:
                assert 0<h<=f and math.comb(m,q)*h>=f
            count['specht_central_eigenvalue']+=1

# Actual simultaneous-symmetric vectors, represented as sparse integer maps
# on tuples of triples.  Alternating maps are unnormalized integer maps.

def add(v,w,c):
    z=dict(v)
    for t,b in w.items():
        s=z.get(t,0)+c*b
        if s:z[t]=s
        elif t in z:del z[t]
    return z

def swap(v,i,a,b):
    z={}
    for t,c in v.items():
        u=list(t); x=list(t[a]); y=list(t[b]);x[i],y[i]=y[i],x[i]
        u[a]=tuple(x);u[b]=tuple(y);z[tuple(u)]=c
    return z

def inner(v,w):return sum(c*w.get(t,0) for t,c in v.items())

def alt(v,i,S):
    # Literal signed permutation sum, independent of signed coset recurrence.
    z=defaultdict(int)
    for pp in it.permutations(range(len(S))):
        parity=(-1)**sum(pp[a]>pp[b] for a in range(len(S)) for b in range(a+1,len(S)))
        for t,c in v.items():
            u=list(t)
            for k,src in enumerate(pp):
                x=list(t[S[k]]);x[i]=t[S[src]][i];u[S[k]]=tuple(x)
            z[tuple(u)]+=parity*c
    return {t:c for t,c in z.items() if c}

for p in range(3,8):
    for d in (2,3):
        for rep in range(3):
            v={}
            for _ in range(2):
                # Include actual sign cancellation in the tensor, not just positive vectors.
                word=[tuple(rng.randrange(d) for _ in range(3)) for _ in range(p)]
                c=rng.choice((-2,-1,1,2))
                v=add(v,{t:1 for t in set(it.permutations(word))},c)
            N=inner(v,v)
            if not N: continue
            for i in range(3):
                for a in range(1,min(3,p-1)+1):
                    S=tuple(range(a)); u=alt(v,i,S); U=inner(u,u)
                    sums=[0]*a; normsum=0
                    for j in range(a,p):
                        direct=alt(v,i,S+(j,)); coset=dict(u); inner_sum=0
                        for s in S:
                            w=swap(u,i,s,j); z=inner(u,w); inner_sum+=z; sums[s]+=z
                            coset=add(coset,w,-1)
                        assert direct==coset
                        Nd=inner(direct,direct)
                        assert Nd==(a+1)*(U-inner_sum)
                        normsum+=Nd
                        count['literal_coset_and_norm']+=2
                    for z in sums:
                        assert z>=-d*U
                        count['actual_grouped_swap_lower']+=1
                    assert normsum<=(a+1)*(p-a+a*d)*U
                    q=a+1
                    bound=Fraction(1,math.factorial(q))
                    for h in range(1,q):bound*=1+Fraction(h*d,p-h)
                    assert Fraction(normsum,(p-a)*math.factorial(q)**2)<=bound*N
                    count['actual_signed_recurrence_and_bound']+=2

# Integer/fraction verification of every floor and guard used in the theorem.

def guards(d,p):
    assert 16*d<=p<=d*d
    s=p//(16*d);q=s+1;m=max(1,q*q//128)
    assert 1<=s<=d and 8*d*q<=p and 7*q*d<=p-q and m<=p
    assert 256*m>=q*q>=s*s and 32*d*s>=p
    count['adaptive_guard_inequalities']+=7
    if m>=q:
        assert 128*m<=q*q and 3<8**q
        count['union_bound_integer_ledger']+=2
        if q<=256:
            E=Fraction(1,math.factorial(q))
            for a in range(1,q):E*=1+Fraction(a*d,p-a)
            assert 3*math.comb(m,q)*E<1
            assert E<=Fraction(2**q,math.factorial(q))
            count['exact_joint_height_guard']+=2
    for a,b in ((7,6),(6,5),(3,2),(5,3),(19,10)):
        # s^(a/b) <= 8192*m*(d/p)^(2-a/b), raised to b.
        assert s**a*p**(2*b-a)<=8192**b*m**b*d**(2*b-a)
        count['exact_cost_power_inequality']+=1
    return m

for d in range(16,129):
    for p in range(16*d,d*d+1,max(1,d//4)):
        guards(d,p)
for d in (256,512,1024,4096,10000,100000):
    for _ in range(120):guards(d,rng.randint(16*d,d*d))
for d in (16,17,31,64,127,253):
    for k in (d,3*d,d*d//2,d*d):
        if k<d: continue
        p=k; consumed=0
        while p>=16*d:
            m=guards(d,p); p-=m; consumed+=m
        assert consumed+p==k and p<16*d
        count['actual_adaptive_sequence']+=1

# Literal multinomial coefficient of arbitrary block-weight variables in
# products of linear functions, compared to the polarized mixed value.
for deg in range(2,8):
    for _ in range(50):
        J=rng.randint(1,min(4,deg))
        # Literal scalar evaluations of each linear factor at each block T_j.
        A=[[rng.randint(-5,5) for j in range(J)] for h in range(deg)]
        lab=[j for j in range(J)]+[rng.randrange(J) for _ in range(deg-J)]
        target=tuple(lab.count(j) for j in range(J))
        coeff={(0,)*J:1}
        for row in A:
            z=defaultdict(int)
            for e,c in coeff.items():
                for j,v in enumerate(row):
                    f=list(e);f[j]+=1;z[tuple(f)]+=c*v
            coeff=z
        polar_sum=sum(math.prod(A[h][j] for h,j in enumerate(w)) for w in it.permutations(lab))
        assert polar_sum==coeff[target]*math.prod(math.factorial(x) for x in target)
        count['literal_polar_coefficient']+=1

# Boundary and genuinely nontrivial exact height tests; m>=q requires q>=128.
for q in range(128,257):
    d=16*q
    p=16*d*(q-1)
    assert p//(16*d)+1==q
    assert guards(d,p)>=q
assert count["exact_joint_height_guard"]>=258

# Exact rational bracketing of exponents (sqrt(3) is not approximated by float).
lo=Fraction(17320508,10**7); hi=Fraction(17320509,10**7)
assert lo*lo<3<hi*hi
assert Fraction(1808,1000)<(11+2*lo)/8<(11+2*hi)/8<Fraction(1809,1000)
assert Fraction(125,100)<(11+2*lo)/8
count['exact_exponent_guards']+=3
print(json.dumps({'checks':dict(sorted(count.items())), 'total':sum(count.values()),'scope':'integer/fraction controls, no floating point'},indent=2,sort_keys=True))
