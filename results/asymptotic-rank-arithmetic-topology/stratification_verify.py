#!/usr/bin/env python3
import itertools,json,math

def primes(n):return [p for p in range(2,n+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
def factor(q):
    out={};p=2
    while p*p<=q:
        while q%p==0:out[p]=out.get(p,0)+1;q//=p
        p+=1
    if q>1:out[q]=out.get(q,0)+1
    return out
def free(q):return all(e<4 for e in factor(q).values())
def labels(n):return [q for q in range(2,math.isqrt(n)+1) if free(q)]
def dp(n,qs):
    a=[1]+[0]*n
    for q in qs:
        for j in range(q*q,n+1):a[j]+=a[j-q*q]
    return a
def logs(n,qs):
    b=[0]*(n+1)
    for q in qs:
        for j in range(q*q,n+1,q*q):b[j]+=q*q
    a=[1]
    for j in range(1,n+1):
        tot=sum(b[k]*a[j-k] for k in range(1,j+1))
        assert tot%j==0
        a.append(tot//j)
    return a
N=814;qs=labels(N);ps=primes(max(qs))
keys={tuple(factor(q).get(p,0) for p in ps) for q in qs}
assert len(keys)==len(qs) and (0,)*len(ps) not in keys
a=dp(N,qs);assert a==logs(N,qs)
L=sum(a)
assert L==542914224 and N**3+1==539353145 and L>N**3+1
assert all(sum(a[:j+1])<=j**3+1 for j in range(2,N))
cs=[]
for n in [8,25,100,200,400,700,814,1000,2000]:
    ls=labels(n);c=dp(n,ls)
    assert c==logs(n,ls)
    cs.append([n,sum(c)])
for n in range(1,30):
    ls=labels(n)
    brute=sum(sum(q*q*c for q,c in zip(ls,t))<=n for t in itertools.product(*(range(n//(q*q)+1) for q in ls)))
    assert brute==sum(dp(n,ls))

# Formal quotient Q[x_1,...,x_s]/(x_i^4-p_i), reduced mod a prime.
# Nonzero determinant of the Krylov matrix proves independent powers over Q
# in this radical-basis algebra for these finite fixtures.
def krylov(ps,mod):
    s=len(ps);D=4**s
    def times(v):
        w=[0]*D
        for idx,c in enumerate(v):
            if not c:continue
            for i,p in enumerate(ps):
                j=(idx//4**i)%4
                dest=idx+4**i if j!=3 else idx-3*4**i
                w[dest]=(w[dest]+c*p*p*(1 if j!=3 else p))%mod
        return w
    basis={};v=[1]+[0]*(D-1)
    for _ in range(D):
        x=v[:]
        for j in range(D):
            if x[j]==0:continue
            if j in basis:
                b=basis[j];f=x[j]
                for k in range(j,D):x[k]=(x[k]-f*b[k])%mod
            else:
                f=pow(x[j],-1,mod)
                basis[j]=[(z*f)%mod for z in x]
                break
        v=times(v)
    return len(basis)
kr=[]
for ps0 in [(2,),(2,3),(2,3,5),(3,5,7),(2,3,5,7)]:
    for mod in (65537,1000003,10000019):
        assert all(mod%d for d in range(2,math.isqrt(mod)+1))
        rk=krylov(ps0,mod)
        if rk==4**len(ps0):break
    assert rk==4**len(ps0)
    kr.append([list(ps0),mod,rk])
support=0
for blocks in [[],[1],[2],[3,2],[4,2,2],[6,5,2,1],[2,3,4,5,6]]:
    n=sum(q*q for q in blocks)+3;T=set();off=0
    for q in blocks+[1,1,1]:
        for i,j,k in itertools.product(range(q),repeat=3):
            T.add((off+i*q+j,off+j*q+k,off+k*q+i))
        off+=q*q
    assert off==n and len(T)==sum(q**3 for q in blocks)+3
    for u in range(3):
        others={};active=set()
        for row in T:
            k=tuple(row[i] for i in range(3) if i!=u)
            assert k not in others or others[k]==row[u]
            others[k]=row[u];active.add(row[u]);support+=1
        assert len(active)==n
profiles=0
for D in range(1,5):
    for C in range(1,6):
        actual=sum(sum(t)<=C for t in itertools.product(range(C+1),repeat=D+1))
        assert actual==math.comb(D+C+1,C);profiles+=actual
prime_cost=[]
for n in (4,8,16,25,36,64,100,144):
    p=primes(math.isqrt(n));reach=[set() for _ in range(n+1)];reach[0].add(0)
    for q in range(2,math.isqrt(n)+1):
        mask=sum(1<<p.index(d) for d in factor(q))
        for cost in range(q*q,n+1):
            reach[cost].update(x|mask for x in reach[cost-q*q])
    exact=max(x.bit_count() for r in reach for x in r)
    pref=0;expected=0
    for d in p:
        if pref+d*d>n:break
        pref+=d*d;expected+=1
    assert exact==expected;prime_cost.append([n,exact])
# Exact two-budget optimum using finite radical intervals, not floating point.
# For these small dimensions every q>=2 is fourth-power-free; any nonempty sum
# is irrational by the basis argument, so strict brackets decide integer E.
def within(blocks,E):
    if not blocks:return True
    D=1
    while True:
        lo=sum(math.isqrt(math.isqrt(q**9*D**4))-q*q*D for q in blocks)
        if lo>=E*D:return False
        if lo+len(blocks)<=E*D:return True
        D*=2
def multisets(n,q=2):
    if q*q>n:yield ();return
    for j in range(n//(q*q)+1):
        for rest in multisets(n-j*q*q,q+1):yield (q,)*j+rest
two_budget=[]
for n in (16,25,40,64,100,144):
    data=[(blocks,len(set().union(*(set(factor(q)) for q in blocks)))) for blocks in multisets(n)]
    p=primes(math.isqrt(n))
    for E in (1,3,7,15,40,100):
        exact=max(s for blocks,s in data if within(blocks,E))
        best=0;ss=0
        for p0 in p:
            ss+=p0*p0
            if ss>n or not within(tuple(p[:best+1]),E):break
            best+=1
        assert exact==best
        two_budget.append([n,E,exact])

print(json.dumps(dict(dimension=N,alphabet=qs,distinct_concise_values=L,irreducible_chain_cap=N**3+1,reducible_thresholds_at_least=L-N**3-1,rank_counts=cs,radical_krylov=kr,literal_support_positions=support,profiles=profiles,prime_budget=prime_cost,two_budget=two_budget),sort_keys=True,indent=2))
