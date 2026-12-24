import itertools as I, math, random, json
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
rng=random.Random(2361642); c=Counter()
@lru_cache(None)
def parts(n, cap=None):
    if n==0:return ((),)
    if cap is None:cap=n
    return tuple((a,)+p for a in range(min(n,cap),1-1,-1) for p in parts(n-a,a))
def degree(x):return sum(x)-(x[0] if x else 0)
@lru_cache(None)
def hooks(x):
    return tuple(tuple(x[i]-j+sum(r>j for r in x[i+1:]) for j in range(x[i])) for i in range(len(x)))
@lru_cache(None)
def dim(x):
    den=math.prod(h for row in hooks(x) for h in row)
    n=math.factorial(sum(x)); assert n%den==0
    return n//den
@lru_cache(None)
def add(x):
    out=[]
    for i in range(len(x)+1):
        if i==len(x):out.append(x+(1,))
        elif i==0 or x[i]<x[i-1]:out.append(x[:i]+(x[i]+1,)+x[i+1:])
    return tuple(out)
def top(x):return ((x[0]+1,)+x[1:]) if x else (1,)
@lru_cache(None)
def paths(x,k):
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
    r=mu[0]; n=sum(lam); ans=0
    for inner in parts(n-r):
        if len(inner)>len(lam) or any(x>y for x,y in zip(inner,lam)):continue
        cells={(i,j) for i,a in enumerate(lam) for j in range(inner[i] if i<len(inner) else 0,a)}
        if len(cells)!=r:continue
        # Rim hook: connected skew strip with no 2x2.
        if any((i+1,j) in cells and (i,j+1) in cells and (i+1,j+1) in cells for i,j in cells):continue
        first=next(iter(cells));seen={first}; todo=[first]
        for i,j in todo:
            for a,b in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if (a,b) in cells and (a,b) not in seen:seen.add((a,b));todo.append((a,b))
        if seen!=cells:continue
        h=len({i for i,j in cells})-1
        ans+=(-1 if h%2 else 1)*char(inner,mu[1:])
    return ans
def zpart(mu):
    cnt=Counter(mu);return math.prod(a**m*math.factorial(m) for a,m in cnt.items())
for n in range(0,12):
    ps=parts(n)
    assert sum(dim(x)**2 for x in ps)==math.factorial(n)
    for x in ps:
        assert char(x,(1,)*n)==dim(x)
        assert sum(dim(y) for y in add(x))==(n+1)*dim(x)
        a=F(dim(top(x)),(n+1)*dim(x))
        gap=(x[0] if x else 0)-(x[1] if len(x)>1 else 0)+1
        assert a<=F(1,gap)
        if n:assert a==math.prod(F(h,h+1) for h in hooks(x)[0])
        c['hook_branch_controls']+=1
    # Character row orthogonality via exact class distribution.
    for i,x in enumerate(ps):
        for y in ps[i:]:
            assert sum(F(char(x,mu)*char(y,mu),zpart(mu)) for mu in ps)==int(x==y)
            c['character_orthogonality']+=1
# Exact small group subgroup kernels (3), all degrees, all subgroup conjugacy classes.
for n in range(1,11):
    for k in range(1,n+1):
        m=n-k; index=math.factorial(n)//math.factorial(m); ps=parts(n); nus=parts(m)
        coeff={}
        for nu in nus:
            dp=paths(nu,k)
            assert sum(dim(x)*npath for x,npath in dp.items())==index*dim(nu)
            coeff[nu]={d:sum(F(dim(x)*v,index*dim(nu)) for x,v in dp.items() if degree(x)==d) for d in range(n)}
            assert sum(coeff[nu].values())==1
            if k==1:
                assert coeff[nu][degree(nu)]==F(dim(top(nu)),n*dim(nu))
                assert all(not a or d in (degree(nu),degree(nu)+1) for d,a in coeff[nu].items())
                for d in range(n-1):
                    v=coeff[nu][d]*coeff[nu][d+1]
                    if d<=n//4:assert v<=F(2,n)
                    c['degree_band']+=1
            c['branch_path_normalization']+=1
        for mu in nus:
            ext=tuple(sorted(mu+(1,)*k,reverse=True))
            for d in range(n):
                left=sum(F(dim(x)*char(x,ext),math.factorial(n)) for x in ps if degree(x)==d)
                right=sum(coeff[nu][d]*F(dim(nu)*char(nu,mu),math.factorial(m)) for nu in nus)
                assert left==right
                c['literal_subgroup_kernel']+=1
# Independent central convolution idempotency, exact small full permutation groups.
def comp(a,b):return tuple(a[i] for i in b)
def inv(a):
    out=[0]*len(a)
    for i,x in enumerate(a):out[x]=i
    return tuple(out)
@lru_cache(None)
def cyc(a):
    seen=set(); ls=[]
    for i in range(len(a)):
        if i in seen:continue
        j=i; l=0
        while j not in seen:seen.add(j);l+=1;j=a[j]
        ls.append(l)
    return tuple(sorted(ls,reverse=True))
for n in range(2,6):
    ps=list(I.permutations(range(n))); group=len(ps)
    bydegree=[{a:sum(dim(x)*char(x,cyc(a)) for x in parts(n) if degree(x)==d) for a in ps} for d in range(n)]
    for a in ps:
        for i in range(n):
            for j in range(n):
                val=sum(bydegree[i][b]*bydegree[j][comp(inv(b),a)] for b in ps)
                assert val==(group*bydegree[i][a] if i==j else 0)
                c['central_convolution']+=1
    # literal coset translated entries for k assignments, normalizations same.
    for k in range(1,n):
        chosen=rng.sample(range(n),k); perm=rng.choice(ps)
        specified={i:perm[i] for i in chosen}
        coset=[a for a in ps if all(a[i]==j for i,j in specified.items())]
        hk=[a for a in ps if all(a[i]==i for i in chosen)]
        assert len(coset)==math.factorial(n-k)
        assert set(coset)=={comp(perm,a) for a in hk}
        for a,b in I.product(hk,hk):
            assert cyc(comp(inv(a),b))==cyc(comp(inv(comp(perm,a)),comp(perm,b)))
            c['coset_relative_kernel']+=1
# Large n low-degree eligible paths, exact selective compression and hook bound.
for n in (16,20,24,32,40,48,64,80,100,128,160):
    for k in sorted(set((1,2,3,4,max(1,n//8),n//4))):
        for d in sorted(set((0,k//4,k//2))):
            m=n-k
            # sample all low partitions for modest degree, otherwise limited.
            nu0=[]
            for e in range(d+1):
                for tail in parts(e):
                    if not tail or m-e>=tail[0]:nu0.append((m-e,)+tail)
            if len(nu0)>20:nu0=rng.sample(nu0,18)+[(m,),(m-d,)+(1,)*d] if d else [(m,)]
            for nu in set(nu0):
                di={nu:1}
                for t in range(k):
                    nxt=defaultdict(int)
                    for a,v in di.items():
                        at=F(dim(top(a)),(m+t+1)*dim(a))
                        assert at<=F(2,n)
                        c['eligible_top_probability']+=1
                        for b in add(a):
                            if degree(b)<=d:nxt[b]+=v
                    di=dict(nxt)
                idx=math.factorial(n)//math.factorial(m)
                val=sum(F(dim(a)*v,idx*dim(nu)) for a,v in di.items())
                assert val<=2**k*F(2,n)**(k-d)
                c['large_selective_compression']+=1
# Switching count on arbitrary remaining bipartite graph, exact permutation support.
for n in range(2,8):
    perms=list(I.permutations(range(n)))
    for trial in range(60):
        planted=rng.choice(perms)
        forbid={(i,j) for i in range(n) for j in range(n) if j!=planted[i] and rng.randrange(5)==0}
        good=[a for a in perms if all((i,j) not in forbid for i,j in enumerate(a))]
        assert planted in good
        for i in range(n):
            j=planted[i] if rng.randrange(2) else rng.randrange(n)
            yes=[a for a in good if a[i]==j]; no=set(a for a in good if a[i]!=j)
            swaps=set(); deg_i=sum((i,b) in forbid for b in range(n));deg_j=sum((b,j) in forbid for b in range(n))
            for a in yes:
                valid=0
                for l in range(n):
                    if l==i or (i,a[l]) in forbid or (l,j) in forbid:continue
                    b=list(a);b[i],b[l]=b[l],b[i];b=tuple(b); valid+=1
                    assert b in no and b not in swaps;swaps.add(b)
                    l0=b.index(j); b0=list(b);b0[i],b0[l0]=b0[l0],b0[i]
                    assert tuple(b0)==a
                    c['switching_pairs']+=1
                assert valid>=max(0,n-1-deg_i-deg_j)
            assert len(no)>=len(yes)*max(0,n-1-deg_i-deg_j)
            c['switching_counts']+=1
# Literal PAQ, distinct output graph extraction.
for n in range(2,17):
    for trial in range(35):
        pi=list(range(n));sig=list(range(n));rng.shuffle(pi);rng.shuffle(sig)
        A=[[n*i+j for j in range(n)] for i in range(n)]
        P=[[int(pi[i]==t) for t in range(n)] for i in range(n)]
        Q=[[int(sig[j]==t) for j in range(n)] for t in range(n)]
        PI=[[sum(x*y for x,y in zip(row,col)) for col in zip(*A)] for row in P]
        C=[[sum(x*y for x,y in zip(row,col)) for col in zip(*Q)] for row in PI]
        r=rng.randrange(1,n*n+1); edges=rng.sample(list(I.product(range(n),repeat=2)),r)
        rows={};cols={}
        for i,j in edges:
            a,b=divmod(C[i][j],n)
            assert (a,b)==(pi[i],sig[j])
            rows[i]=a;cols[j]=b;c['literal_mapping']+=1
        assert len(rows)*len(cols)>=r and max(len(rows),len(cols))**2>=r
        c['selected_graph']+=1
# Reverse charge token arithmetic w/ quantum scale an integer sqrt n or classical scale n.
for D in (2,3,5,11,19,37):
    for _ in range(80):
        T=rng.randrange(1,1600);u=[rng.randrange(2,100) for _ in range(T)]
        b=T; used=0
        while b:
            ok=[a for a in range(b) if D*u[a]<=b-a]
            if not ok:
                assert 2*D*sum(u[:b])>=b*(b+1)
                used+=b;break
            a=max(ok);ell=b-a
            assert D*u[a]<=ell and ell>=2
            assert all(D*u[j]>b-j for j in range(a+1,b))
            assert 4*D*sum(u[a:b])>=ell*ell
            used+=ell;b=a;c['reverse_windows']+=1
        assert used==T
print(json.dumps(dict(sorted(c.items())),indent=2,sort_keys=True))
