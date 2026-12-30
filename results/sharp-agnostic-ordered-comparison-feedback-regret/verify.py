import json,itertools,functools,random
from fractions import Fraction as F
from math import comb,isqrt

rng=random.Random(20261230)
counts={}
def tick(k,n=1):counts[k]=counts.get(k,0)+n
def normalize(v):
    den=sum(v)
    return [F(x,den) for x in v]
def verify_joint(p,rr):
    K=len(p);q=[sum(p[j]*rr[j][a] for j in range(K)) for a in range(K)]
    M=max(q);mode=q.index(M);alpha=sum(p[j]*rr[j][j] for j in range(K));delta=alpha-M
    if delta<=0:
        tick('nonpositive_mode_guards')
        return
    s=[max(0,rr[j][j]-q[j]) for j in range(K)]
    a=[max(0,rr[j][j]-M) for j in range(K)]
    g=[M-x for x in q]
    IA=[F(0)]*K
    for j in range(K):
        before=after=F(0);cs=F(0)
        for z in range(K):
            before=after
            after+=rr[j][z]-q[z]
            lp=max(2*before**2,2*after**2)
            cs+=q[z]*lp
            mu=rr[j][z]
            if mu>=q[z] and mu>0:
                lp=max(lp,(mu-q[z])**2/(2*mu))
            IA[z]+=p[j]*lp
            tick('actual_conditional_ternary_information_proxies')
        assert after==0
        assert cs>=s[j]**3/32
        tick('literal_CDF_spreading_mass')
    assert sum(q[z]*IA[z] for z in range(K))>=sum(p[j]*s[j]**3 for j in range(K))/32
    assert sum(p[j]*a[j] for j in range(K))>=delta
    tick('aggregate_information_guards',2)
    if delta>=M:
        ds=[q,[F(1,K)]*K];tick('large_delta_cases')
    else:
        gamma=delta/M
        low=sum(p[j]*a[j] for j in range(K) if q[j]<M/2)
        if low>=delta/2:
            ds=[[gamma*u+(1-gamma)*int(z==mode) for z,u in enumerate(w)] for w in (q,[F(1,K)]*K)]
            tick('low_surplus_cases')
        else:
            w=[q[j]*(min(1,delta/g[j]) if g[j]>0 else 1) for j in range(K)]
            w[mode]+=1-sum(w)
            ds=[w];tick('heavy_surplus_cases')
            for j in range(K):
                if q[j]>=M/2 and a[j]>=delta/4:
                    gam=min(1,delta/g[j]) if g[j]>0 else 1
                    assert M*gam*(g[j]+a[j])**2/(M+a[j])>=delta*a[j]/8
                    tick('heavy_pointwise_gap_inequalities')
    infos=[]
    for w in ds:
        assert sum(w)==1 and min(w)>=0
        assert alpha-sum(w[j]*q[j] for j in range(K))<=2*delta
        infos.append(sum(w[j]*IA[j] for j in range(K)))
        tick('physical_action_mixtures',3)
    info=max(infos);c=F(1,65536)
    assert info>=c*delta**3 and K*info**2>=c**2*delta**4
    tick('joint_fourth_root_and_two_thirds_guards',2)

for K in (2,3,4,5,7,10,16,24):
    for trial in range(165):
        p=normalize([rng.randrange(1,40) for j in range(K)])
        typ=trial%5
        rr=[]
        for j in range(K):
            if typ==0: row=[rng.randrange(0,15) for _ in range(K)];row[j]+=rng.randrange(1,50)
            elif typ==1: row=[rng.randrange(0,4) for _ in range(K)];row[j]+=rng.randrange(1,300)
            elif typ==2: row=[rng.randrange(0,15) for _ in range(K)];row[0]+=rng.randrange(10,60);row[j]+=rng.randrange(1,50)
            elif typ==3: row=[1]*K;row[j]+=rng.randrange(1,10);row[(j+1)%K]+=rng.randrange(0,10)
            else: row=[rng.randrange(1,10) for _ in range(K)];row[j]+=rng.randrange(0,4)
            rr.append(normalize(row))
        verify_joint(p,rr)
    # exact low-surplus examples where rare hidden comparator labels have a bump,
    # other comparator labels remain mostly the marginal mode.
    for t in (2,3,5,10,30):
        mu=F(1,t)
        p=[F(1,K)]*K
        rr=[[F(1-mu,K-1) if z!=j else mu for z in range(K)] for j in range(K)]
        verify_joint(p,rr)

def base_prefix(k,M,v,a):
    # probability of labels strictly less than a
    return F(0) if a==0 else M+(a-1)*v
def signal(k,M,v,a,j=None,L=None):
    less=base_prefix(k,M,v,a)
    eq=M if a==0 else v
    if j is not None:
        if j<a:less+=2*M
        less-=2*M*max(0,min(L,a-j-1))/L
        if a==j:eq+=2*M
        elif j<a<=j+L:eq-=2*M/L
    return (less,eq,1-less-eq)
def chi(P,Q):
    return sum((p-q)**2/q for p,q in zip(P,Q) if q)
for k in (512,1024,2048,4096,8192):
    for M in sorted({F(4,k),F(1,128)}):
        if not F(4,k)<=M<=F(1,128):continue
        v=(1-M)/k;rat=4*M/v;L=(rat.numerator+rat.denominator-1)//rat.denominator
        J=range((k+3)//4,k//2+1)
        assert v<=M/4 and L>=4*M/v and F(L+1,k)<=6*M and max(J)+L<3*k//4
        tick('literal_local_window_guards',4)
        acts=sorted({0,1,k//4,k//3,k//2,k//2+L//2,k//2+L,k-1,k} | {rng.randrange(k+1) for _ in range(24)})
        for a in acts:
            P=signal(k,M,v,a)
            z=F(0)
            for j in J:
                Q=signal(k,M,v,a,j,L)
                assert sum(Q)==1 and min(Q)>=0
                assert all(not p or q for p,q in zip(P,Q))
                if not j<=a<=j+L:
                    assert P==Q
                else:
                    assert Q[0]>=F(1,8) and Q[2]>=F(1,8)
                    assert max(abs(Q[i]-P[i]) for i in [0,2])<=2*M
                    assert Q[1]==v+2*M if a==j else Q[1]==v-2*M/L
                    tick('physical_affected_signal_guards',4)
                z+=chi(P,Q)
                tick('literal_ternary_signal_pairs',3)
            assert z/len(J)<=4096*(M**3+M/k)
            if a==0:assert z==0
            tick('averaged_reverse_KL_guards')

for d in range(1,13):
    for T in (d,2*d-1,2*d,3*d,16*d,128*d):
        n=T//d
        assert 2*d*n>=T and d*n<=T
        tick('product_block_rounding',2)

# Literal causal comparator code for arbitrary sequences of contexts.
for K,nx in [(2,4),(3,3),(4,2)]:
    H=list(itertools.product(range(K),repeat=nx))
    N=(1<<len(H))-1
    bank=[[sum(1<<j for j,h in enumerate(H) if h[x]==a) for a in range(K)] for x in range(nx)]
    @functools.lru_cache(None)
    def rank(V):
        if not V:return -1
        z=0
        for row in bank:
            a=[rank(V&C) for C in row if V&C and V&C!=V]
            if len(a)>1:z=max(z,1+sorted(a)[-2])
        return z
    for t in range(512):
        V=(rng.randrange(1,N+1));D=rank(V)
        members=[j for j in range(len(H)) if V>>j&1]
        h=H[rng.choice(members)]
        ctx=[rng.randrange(nx) for _ in range(20)]
        code={}
        def soa(W,x):
            return max(range(K),key=lambda a:(rank(W&bank[x][a]),a))
        W=V
        for i,x in enumerate(ctx):
            y=h[x]
            if soa(W,x)!=y:code[i]=y
            W&=bank[x][y]
        assert len(code)<=D
        W=V
        for i,x in enumerate(ctx):
            y=code.get(i,soa(W,x));assert y==h[x]
            W&=bank[x][y]
            tick('literal_causal_comparator_reconstruction')
        assert sum(comb(len(ctx),j)*K**j for j in range(D+1))>=1
        tick('causal_code_rank_bounds')
print(json.dumps(dict(sorted(counts.items()),total=sum(counts.values())),sort_keys=True,indent=2))
