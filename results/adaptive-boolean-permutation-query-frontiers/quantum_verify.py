import itertools as I, math, random, json
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
rng=random.Random(1752026); c=Counter(); p=F(1,4)
@lru_cache(None)
def parts(n,lim=None):
    if n==0:return ((),)
    if lim is None:lim=n
    return tuple((a,)+q for a in range(min(n,lim),0,-1) for q in parts(n-a,a))
def degree(x):return sum(x)-(x[0] if x else 0)
@lru_cache(None)
def dim(x):
    den=math.prod(x[i]-j+sum(r>j for r in x[i+1:]) for i in range(len(x)) for j in range(x[i]))
    num=math.factorial(sum(x));assert num%den==0;return num//den
@lru_cache(None)
def add(x):
    out=[]
    for i in range(len(x)+1):
        if i==len(x):out.append(x+(1,))
        elif i==0 or x[i]<x[i-1]:out.append(x[:i]+(x[i]+1,)+x[i+1:])
    return tuple(out)
@lru_cache(None)
def grow(x,k):
    di={x:1}
    for _ in range(k):
        nxt=defaultdict(int)
        for a,v in di.items():
            for b in add(a):nxt[b]+=v
        di=dict(nxt)
    return di
@lru_cache(None)
def char(lam,mu):
    if not mu:return int(not lam)
    r=mu[0];ans=0
    for inner in parts(sum(lam)-r):
        if len(inner)>len(lam) or any(x>y for x,y in zip(inner,lam)):continue
        cells={(i,j) for i,a in enumerate(lam) for j in range(inner[i] if i<len(inner) else 0,a)}
        if len(cells)!=r:continue
        if any((i+1,j) in cells and (i,j+1) in cells and (i+1,j+1) in cells for i,j in cells):continue
        first=next(iter(cells));seen={first};todo=[first]
        for i,j in todo:
            for a,b in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if (a,b) in cells and (a,b) not in seen:seen.add((a,b));todo.append((a,b))
        if seen!=cells:continue
        sign=-1 if (len({i for i,j in cells})-1)%2 else 1
        ans+=sign*char(inner,mu[1:])
    return ans
def zpart(mu):return math.prod(a**m*math.factorial(m) for a,m in Counter(mu).items())
@lru_cache(None)
def shuffle_mass(n,s):
    return sum(F(math.comb(n-s,m-s),math.factorial(m))*p**m*(1-p)**(n-m) for m in range(s,n+1))
# Two exact ways to compute central noise eigenvalues, character convolution and invariant traces.
for n in range(1,12):
    ps=parts(n);N=math.factorial(n);m0=n//2
    assert sum(F(N,zpart(mu))*shuffle_mass(n,n-mu.count(1)) for mu in ps)==1
    for lam in ps:
        eig=sum(F(N*char(lam,mu),zpart(mu)*dim(lam))*shuffle_mass(n,n-mu.count(1)) for mu in ps)
        tr=sum(F(math.comb(n,m)*grow((m,) if m else (),n-m).get(lam,0),dim(lam))*p**m*(1-p)**(n-m) for m in range(n+1))
        assert eig==tr and 0<=eig<=1
        d=degree(lam)
        if d<=n//4:
            inv= grow((m0,) if m0 else (),n-m0).get(lam,0)
            assert inv==math.comb(n-m0,d)*dim(lam[1:])
            assert dim(lam)<=math.comb(n,d)*dim(lam[1:])
            assert F(inv,dim(lam))>=F(1,4)**d
            assert eig>=F(1,8)**d
            if d==0:assert eig==1
            c['skew_eigenvalue_controls']+=1
        mix=F(1,2**(16*n));cap=n//4
        if cap:
            eig2=(1-mix)*eig+mix
            assert eig2>=F(1,2**80)**min(d,cap)
        c['exact_noise_eigenvalues']+=1
# Exact invariant ratio for larger partitions with low first-row deficit:
for n in range(8,101):
    m0=n//2;D=n//4
    for d in (0,1,2,max(2,D//2),D):
        for tail in parts(d)[:10]:
            lam=(n-d,)+tail
            ratio=F(math.comb(n-m0,d)*dim(tail),dim(lam))
            assert 0<ratio<=1 and ratio>=F(1,4)**d
            c['large_skew_dimension_controls']+=1
# Bregman root ratio elementary exact integer exponent tests.
for m in range(1,300):
    assert (m+1)**m*4**m>=math.factorial(m)*5**m
    c['factorial_ratio']+=1
def comp(a,b):return tuple(a[i] for i in b)
def perm_support(p):return sum(i!=v for i,v in enumerate(p))
# Literal shuffle distribution and avoidance row sums with exact fractions for small groups.
for n in range(2,7):
    G=list(I.permutations(range(n)));N=math.factorial(n)
    mass={s:shuffle_mass(n,s) for s in range(n+1)}
    assert sum(mass[perm_support(g)] for g in G)==1
    for trial in range(35):
        pi=rng.choice(G)
        Fset={(i,j) for i,j in I.product(range(n),repeat=2) if pi[i]!=j and rng.randrange(3)==0}
        E=lambda a:all((i,j) not in Fset for i,j in enumerate(a))
        inv={j:i for i,j in enumerate(pi)}; edges=[(i,inv[j]) for i,j in Fset]
        # Check incidence matches actual selected restricted graph.
        avoid=F(0); mrf=F(0)
        for mask in range(1<<n):
            R=[i for i in range(n) if mask>>i&1];m=len(R);Rset=set(R)
            wt=p**m*(1-p)**(n-m)
            MR=sum(i in Rset and j in Rset for i,j in edges)
            assert MR==sum((i,pi[j]) in Fset for i in R for j in R)
            mrf+=wt*MR
            good=0
            for y in I.permutations([pi[j] for j in R]):
                a=list(pi)
                for i,j in zip(R,y):a[i]=j
                good+=E(a)
            if m:
                r_i=[sum((i,pi[j]) not in Fset for j in R) for i in R]
                if all(r_i):
                    den=math.lcm(*r_i)
                    assert good**den<=math.prod(math.factorial(s)**(den//s) for s in r_i)
                else: assert good==0
            avoid+=wt*F(good,math.factorial(m))
            c['literal_partial_shuffle']+=1
        assert mrf==p*p*len(edges)
        direct=sum(mass[perm_support(g)] for g in G if E(comp(pi,g)))
        assert avoid==direct and avoid**n<=F(99999,100000)**len(edges)
        c['avoidance_row_sum']+=1
        # Greedy edge colouring, exact Holder inequality on independent selected rows.
        color=[]
        for i,j in edges:
            for bucket,used in color:
                if i not in used and j not in used:bucket.append((i,j));used.update((i,j));break
            else:color.append(([(i,j)],{i,j}))
        C=len(color)
        assert C<=4*n
        if C:
            q=F(100*n-1,100*n); ex=F(0)
            for mask in range(1<<n):
                m=mask.bit_count();k=sum((mask>>i)&1 and (mask>>j)&1 for i,j in edges)
                ex+=p**m*(1-p)**(n-m)*q**k
            assert ex**C <= (1-p*p+p*p*q**C)**len(edges)
            assert ex**n<=F(99999,100000)**len(edges)
            c['holder_controls']+=1
# Literal source, expander, many-zero union bound inherited; independent fresh fixtures.
def bm(a,b):return [[int(any(x and y for x,y in zip(row,col))) for col in zip(*b)] for row in a]
for n in range(6,48):
 for h in range(1,min(6,n//2)+1):
    L=n//(2*h);B=h*L;d=max(1,L//16)
    labels=[i%L for i in range(n)];rng.shuffle(labels);cnt=Counter(labels)
    V=[[0]*n for _ in range(B)];cols=[set(rng.sample(range(B),d)) for _ in range(n)]
    for j,S in enumerate(cols):
        for t in S:V[t][j]=1
    X=[[0]*n for _ in range(n)];Y=[[0]*n for _ in range(n)];P=[];Q=[]
    for g in range(h):
        pi=list(range(n));sig=list(range(n));rng.shuffle(pi);rng.shuffle(sig);P.append(pi);Q.append(sig)
        for i,t in I.product(range(n),range(L)):
            X[i][g*L+t]=int(labels[pi[i]]==t);Y[g*L+t][i]=V[g*L+t][i]
            X[i][B+g*L+t]=V[g*L+t][i];Y[B+g*L+t][i]=int(labels[sig[i]]==t)
    Z=bm(X,Y)
    for i,j in I.product(range(n),repeat=2):
        assert Z[i][j]==int(any(V[g*L+labels[P[g][i]]][j] or V[g*L+labels[Q[g][j]]][i] for g in range(h)))
        c['boolean_positions']+=1
    for e in range(1,h+1):
        J=rng.sample(range(n),e);union=set().union(*(cols[j] for j in J))
        Fg=[{t%L for t in union if t//L==g} for g in range(h)]
        assert sum(len(s) for s in Fg)==len(union)
        actual=sum(cnt[t] for s in Fg for t in s)
        assert actual>=F(n,2*L)*len(union)
        c['forbidden_mass_controls']+=1
# Expander counting samples for both high h fixed L and fixed h big L.
for h,L in ((16,100000),(32,100000),(64,200000),(128,100000),(4096,10000)):
 N=h*L;n=2*N;d=L//100
 for e in (1,2,8,16,min(h//2,32),min(h,64)):
    if e>h or e<1:continue
    t=e*L//1600
    if t<d: c['expander_impossible_event']+=1;continue
    numerator=math.comb(n,e)*math.comb(N,t)*math.comb(t,d)**e
    denominator=math.comb(N,d)**e
    assert numerator*2**e<denominator
    c['expander_union_controls']+=1
# Arithmetic exact reverse charge and h optimization.
for tau in (1,2,4,7,12,23,43):
 for _ in range(80):
    T=rng.randrange(1,1500);u=[rng.randrange(2,200) for _ in range(T)]
    b=T;used=0
    while b:
        ok=[a for a in range(b) if tau*u[a]<=b-a]
        if not ok:
            assert 2*tau*sum(u[:b])>=b*(b+1)
            used+=b;break
        a=max(ok);ell=b-a
        assert ell>=2 and tau*u[a]<=ell
        assert 4*tau*sum(u[a:b])>=ell*ell
        used+=ell;b=a;c['reverse_windows']+=1
    assert used==T
for z in range(1,40):
 for h in range(1,40):
    for r in range(1,60):
        if r<=z or h*h*r<=z*z:
            assert F(r)<=z+F(z*z,h*h);c['inverse_weight_controls']+=1
for d in range(12,75):
 n=2**d
 for e in range(0,d//2+1,2):
    T=n*n*2**e;h=n**5//(4096*T*T)
    if h<2:continue
    L=n//(2*h)
    assert h<=n//4096 and 4*L*h>=n
    assert 4096*T*T*h<=n**5 and 2*4096*T*T*h>=n**5
    assert n**4*h**4*L*T**6*(8192)**3*4>=n**20
    c['parameter_optimization']+=1
print(json.dumps(dict(sorted(c.items())),indent=2,sort_keys=True))
