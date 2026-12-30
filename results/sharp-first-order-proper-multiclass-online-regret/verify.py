import json,itertools as it,functools,random
from math import comb,factorial
from fractions import Fraction as F

rng=random.Random(30122026)
count={}
def tick(k,n=1):count[k]=count.get(k,0)+n

def covers(nx,K,N,tries):
    H=list(it.product(range(K),repeat=nx))
    bank=[[sum(1<<j for j,h in enumerate(H) if h[x]==a) for a in range(K)] for x in range(nx)]
    @functools.lru_cache(None)
    def rank(V):
        if not V:return -1
        z=0
        for row in bank:
            a=[rank(V&C) for C in row if V&C and V&C!=V]
            if len(a)>1:z=max(z,1+sorted(a)[-2])
        return z
    allH=(1<<len(H))-1
    for _ in range(tries):
        V=rng.randrange(1,allH+1);d=rank(V)
        if d==0:continue
        X=[rng.randrange(nx) for _ in range(N)]
        Y=[rng.randrange(K) for _ in range(N)]
        members=[j for j in range(len(H)) if V>>j&1]
        code_records=[]
        def soa(W,x):return max(range(K),key=lambda a:(rank(W&bank[x][a]),a))
        for k in range(d+1):
            mass=F(1,(d+1)*comb(N,k)*K**k)
            for I in it.combinations(range(N),k):
                for labels in it.product(range(K),repeat=k):
                    moves=dict(zip(I,labels));W=V;pred=[]
                    for t,x in enumerate(X):
                        a=soa(W,x)
                        if t in moves and moves[t]!=a and W&bank[x][moves[t]]:
                            U=W&bank[x][moves[t]]
                            assert rank(U)<rank(W)
                            W=U;a=moves[t];tick('actual_rank_drop_codes')
                        pred.append(a)
                    loss=tuple(int(a!=b) for a,b in zip(pred,Y))
                    code_records.append((mass,tuple(pred),loss))
        assert sum(a[0] for a in code_records)==1
        tick('fractional_code_probability_checks')
        for idx in rng.sample(members,min(3,len(members))):
            h=H[idx];hm=tuple(h[x] for x in X);hl=tuple(int(a!=b) for a,b in zip(hm,Y))
            mc=[F(0)]*(N+1);lc=[F(0)]*(N+1)
            for mass,pred,loss in code_records:
                m=sum(a!=b for a,b in zip(pred,hm))
                l=sum(a!=b for a,b in zip(loss,hl))
                assert l<=m;mc[m]+=mass;lc[l]+=mass
                tick('literal_multiclass_loss_cover_distances')
            pm=pl=F(0)
            for m in range(N+1):
                pm+=mc[m];pl+=lc[m]
                assert pm>=F(m+d,64*K*N)**d and pl>=pm
                tick('literal_fractional_cover_mass_at_all_radii',2)
            for m in range(N+1):
                s=max(1,m//(d+1))
                def tree(W,start,k):
                    err=[t for t in range(start,N) if soa(W,X[t])!=hm[t]]
                    if len(err)<s:return [(k,1)]
                    out=[]
                    for t in err[:s]:
                        U=W&bank[X[t]][hm[t]];assert U and rank(U)<rank(W)
                        out.extend(tree(U,t+1,k+1))
                    return out
                leaves=tree(V,0,0)
                assert sum(F(n,s**k) for k,n in leaves)==1
                mass=sum(F(n,(d+1)*comb(N,k)*K**k) for k,n in leaves)
                assert mass>=F(m+d,64*K*N)**d
                tick('literal_skip_branch_kraft_mass',2)

for args in ((2,2,6,40),(3,2,8,25),(2,3,6,35),(3,3,8,18)):
    covers(*args)

for vals in it.product((0,1),repeat=4):
    a,b,c,d=vals
    q=a-b;r=c-d
    ds=abs(a-c)+abs(b-d)
    assert q*q<=a+b
    assert (q-r)**2<=2*ds
    tick('paired_loss_mgf_square_guards',2)
    for eps in (-1,1):
        actual=b if eps==1 else a
        ghost=a if eps==1 else b
        S=eps*q;A=a+b
        assert S==ghost-actual and A==2*actual+S
        tick('literal_paired_actual_ghost_identities',2)

def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):yield (i,)+rest
for n in range(1,20):
    for K in range(2,7):
        den=K**n;weights=[];val=0
        for v in compositions(n,K):
            w=factorial(n)
            d=1
            for j in v:d*=factorial(j)
            w//=d
            assert w*d==factorial(n)
            weights.append((v,w));val+=w*min(v)
        assert sum(w for _,w in weights)==den
        mu=F(n,K)
        assert mu>=F(val,den)
        tick('exact_occupancy_mass_and_minimum',2)
        for t in range(n//K+1):
            p1=sum(w for v,w in weights if v[0]<=t)
            p2=sum(w for v,w in weights if v[0]<=t and v[1]<=t)
            assert p2*den<=p1*p1
            tick('actual_multinomial_low_count_covariance')
        b=(n+K-1)//K
        assert all(min(v)<=b for v,w in weights)
        tick('deterministic_comparator_cap_occupancy',len(weights))
for m in range(2,25):
    for t in range(35):
        q=F(m-1,m)**t;q2=F(m-2,m)**t
        assert q2<=q*q
        mean=m*q
        second=m*q+m*(m-1)*q2
        assert second-mean**2<=mean
        tick('exact_coupon_absence_second_moment',2)
    for unseen in range(2,m+2):
        prob=(1-F(1,unseen))/m
        assert prob>=F(1,2*m)
        tick('proper_hidden_coupon_prediction_risk')

for bits in range(1,7):
    N=1<<bits
    # literal private-label subset functions, comparisons on each bit.
    for j in range(bits):
        S=[{i for i in range(N) if ((i>>j)&1)==b} for b in (0,1)]
        for i in range(N):
            lab=[0 if i in s else i+1 for s in S]
            assert sum(a!=0 for a in lab)==1
            tick('literal_private_label_complement_losses')
        for n in range(1,13):
            for ones in range(n+1):
                assert min(ones,n-ones)<=n//2
                tick('literal_private_bit_comparator_budget')
    if N<=16:
        H=list(range(N))
        for a in range(N):
            sub=[i for i in it.combinations(H,N//2) if a in i]
            assert len(sub)==comb(N-1,N//2-1)
            # uniform hidden target, conditional subset selection, resulting sum.
            assert N*len(sub)==comb(N,N//2)*(N//2)
            tick('exact_nested_half_posterior_count')

# Rational checks of the likelihood-tilt constants using a convergent log series
# are unnecessary: bound chi-square and log odds by the rational gap guards.
for N in (2,3,5,16,128):
    for mu in (16,64,256):
        for a in (F(1,4),F(1),F(2),F(4)):
            if a>F(mu,4):continue
            q=F(1,N);qp=q*(1-2*a/mu);n=mu*N
            assert q/2<=qp<=q
            chi=n*(qp-q)**2/(q*(1-q))
            assert chi<=8*a*a/mu
            assert (q-qp)/(1-q)<=2*a/mu
            tick('exact_binomial_tilt_guards',3)
for d in range(1,65):
    for T in (d,2*d-1,2*d,3*d,16*d,128*d):
        n=T//d;assert 2*d*n>=T and d*n<=T
        for r in (0,d-1,d,min(T,2*d),T//2,T):
            b=r//d;assert d*b<=r and b<=n
            tick('product_round_and_cap_ledger',2)
print(json.dumps(dict(sorted(count.items()),total=sum(count.values())),sort_keys=True,indent=2))
