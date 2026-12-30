#!/usr/bin/env python3
"""Exact finite controls: standard-library integers, rational weights, fixed PRNG."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import comb
import json
import random

checks=Counter()
records={}
def ck(kind, condition=True):
    assert condition, kind
    checks[kind]+=1
def bits(x):
    while x:
        b=x & -x
        yield b
        x-=b
def masks(n):
    return range(1<<n)
def wt(x):
    return x.bit_count()

def hard(m,seed):
    rng=random.Random(seed)
    b=m*m
    d=2*b+2
    D=64*(m+1)**3
    W=4*m*(m+m*m)**2+4*D*m*m+m+2
    C0=4*D
    P=[2*C0]*(2*b)+[4*W]*2
    maxval=6*W+2*C0*m*m
    phiA=[rng.randrange(1<<m) for _ in masks(b)]
    phiB=[rng.randrange(1<<m) for _ in masks(b)]
    theta=[rng.randrange(2) for _ in masks(2*m)]
    blockmask=(1<<m)-1
    bankmask=(1<<b)-1
    @lru_cache(None)
    def bank(x):
        return tuple(wt((x>>(i*m)) & blockmask) for i in range(m))
    def parity(x):
        return sum((w&1)<<i for i,w in enumerate(bank(x)))
    def parts(z):
        return z&bankmask,(z>>b)&bankmask,(z>>(2*b))&1,(z>>(2*b+1))&1
    @lru_cache(None)
    def f(z,no):
        X,Y,a,c=parts(z)
        wx,wy=wt(X),wt(Y)
        s=wx+wy
        alpha=(parity(X)<<m)|phiA[X]
        beta=(phiB[Y]<<m)|parity(Y)
        HA=wt(parity(X)^phiB[Y]); HB=wt(phiA[X]^parity(Y))
        FA=-4*sum((z+wy)**2 for z in bank(X))
        FB=-4*sum((z+wx)**2 for z in bank(Y))
        if (a,c)==(0,0): raw=FA
        elif (a,c)==(0,1): raw=FA-D*s+HA+(theta[beta]^no)
        elif (a,c)==(1,0): raw=FB-D*s
        else: raw=FB-2*D*s-HB+theta[alpha]
        return raw+W+C0*s+2*W*(a+c)
    def expect(z,no):
        X,Y,a,c=parts(z)
        assert not a and not c
        alpha=(parity(X)<<m)|phiA[X]
        beta=(phiB[Y]<<m)|parity(Y)
        return wt(alpha^beta)+(theta[beta]^no)-theta[alpha]
    return d,P,maxval,f,expect

for m,num in [(1,10),(2,8),(3,3)]:
    for seed in range(num):
        d,P,Pmax,f,expect=hard(m,100*m+seed)
        full=(1<<d)-1
        rng=random.Random(921*seed+m)
        Z=list(masks(d)) if m<=2 else [rng.randrange(1<<d) for _ in range(2500)]
        for z in Z:
            zs=tuple(bits(full^z))
            for no in (False,True):
                v=f(z,no)
                ck("literal_integer_range",isinstance(v,int) and 0<=v<=Pmax)
                for b in zs:
                    ck("literal_logical_marginal",0<=f(z|b,no)-v<=P[b.bit_length()-1])
                for i,j in combinations(zs,2):
                    slack=f(z|i,no)+f(z|j,no)-v-f(z|i|j,no)
                    if i|j==((1<<(d-2))|(1<<(d-1))):
                        ck("literal_action_slack",slack==expect(z,no))
                    else:
                        ck("literal_control_or_mixed_slack",slack>=0)
                    if not no: ck("literal_YES_square",slack>=0)
        # Exact all center and noncenter action signs, independent of sample.
        Xs=list(masks(d-2)) if m<=2 else [rng.randrange(1<<(d-2)) for _ in range(1500)]
        for z in Xs:
            for no in (0,1):
                u=1<<(d-2);v=1<<(d-1)
                ck("literal_center_sign",f(z|u,no)+f(z|v,no)-f(z,no)-f(z|u|v,no)==expect(z,no))
        f.cache_clear()

# Exact monotone table-bijection coupling for every short no-cross transcript.
for a in [1,2,3,4]:
    paths=list(product(range(2*a),repeat=3))
    for path in paths:
        side={}
        valid=True
        for z in path:
            s,i=divmod(z,a)
            if i in side and side[i]!=s: valid=False;break
            side[i]=s
        if not valid: continue
        images=set()
        for table in masks(a):
            tau=table ^ sum(1<<i for i,s in side.items() if s==0)
            images.add(tau)
            for z in path:
                s,i=divmod(z,a)
                ck("literal_complement_transcript",((table>>i)&1)==(((tau>>i)&1)^(s==0)))
        ck("literal_complement_bijection",len(images)==1<<a)

# Three one-block kernels (source must have both present and absent coordinates).
def kernel(m,x,j):
    full=(1<<m)-1
    present=list(bits(x));absent=list(bits(full^x))
    assert present and absent
    r=defaultdict(Q)
    if j=='plus':
        r[x]+=Q(1,2)
        for b in absent:r[x|b]+=Q(1,2*len(absent))
    elif j=='minus':
        r[x]+=Q(1,2)
        for b in present:r[x^b]+=Q(1,2*len(present))
    elif j=='flip':
        for b in present:r[x^b]+=Q(1,2*len(present))
        for b in absent:r[x|b]+=Q(1,2*len(absent))
    elif j=='T':
        for v,p in kernel(m,x,'flip').items():
            for u,q in kernel(m,v,'plus').items():
                r[u]+=p*q
    else: raise ValueError(j)
    return dict(r)

# Reverse orbit classes for a given target of weight w. Each is
# (source weight, number of source subsets, one transition probability).
def reverse(m,w,j):
    if j=='plus':
        ans=[(w,1,Q(1,2))]
        if w:ans.append((w-1,w,Q(1,2*(m-w+1))))
    elif j=='minus':
        ans=[(w,1,Q(1,2))]
        if w<m:ans.append((w+1,m-w,Q(1,2*(w+1))))
    else:
        ans=[(w,1,Q(1,4*(m-w+1)))]
        if w:ans.append((w-1,w,Q(1,4*(m-w+1))))
        if w<m:ans.append((w+1,m-w,Q(1,4*(w+1))))
        if w>=2:ans.append((w-2,comb(w,2),Q(1,2*(m-w+2)*(m-w+1))))
        if 0<w<m:ans.append((w,w*(m-w),Q(1,4*w*(m-w+1))))
    return ans
def orbit_moments(m,p,par,j,lo,hi):
    mass=[p**w*(1-p)**(m-w) for w in range(m+1)]
    s2=Q();a2=Q();per={}
    for w in range(m+1):
        ss=Q();aa=Q()
        for wx,count,prob in reverse(m,w,j):
            if lo<=wx<=hi and wx%2==par:
                ss+=count*mass[wx]*prob
                aa+=count*(mass[wx]*prob)**2
        per[w]=(ss,aa)
        s2+=comb(m,w)*ss*ss/mass[w]
        a2+=comb(m,w)*aa/mass[w]
    return s2,a2,per
ps=[Q(1,4),Q(1,3),Q(1,2),Q(2,3),Q(3,4),Q(9,20),Q(11,20)]
for m in range(4,9):
    lo,hi=2,m-2
    for j in ('plus','minus','T'):
        K={x:kernel(m,x,j) for x in masks(m) if lo<=wt(x)<=hi}
        for x,row in K.items():
            ck("literal_kernel_rows",sum(row.values())==1)
            for u,v in row.items():
                ck("literal_kernel_support",v>0 and wt(x^u)<=(2 if j=='T' else 1))
        for p in ps:
            masses=[p**w*(1-p)**(m-w) for w in range(m+1)]
            for par in (0,1):
                s=defaultdict(Q);a=defaultdict(Q)
                for x,row in K.items():
                    if wt(x)%2!=par:continue
                    for u,kx in row.items():
                        g=masses[wt(x)]*kx
                        s[u]+=g;a[u]+=g*g
                s2,a2,per=orbit_moments(m,p,par,j,lo,hi)
                for u in masks(m):
                    ck("literal_reverse_orbit_s",s[u]==per[wt(u)][0])
                    ck("literal_reverse_orbit_a",a[u]==per[wt(u)][1])
                ck("literal_reverse_moments",s2==sum(s[u]**2/masses[wt(u)] for u in masks(m)))
                ck("literal_reverse_moments",a2==sum(a[u]/masses[wt(u)] for u in masks(m)))

# Larger exact weighted moments, parity identities and Taylor-bound controls.
worst_s=Q();worst_a=Q()
for m in [16,24,32,48,64,96,128,192,256]:
    lo=(m+7)//8+2;hi=(7*m)//8-2
    for p in ps:
        for par in [0,1]:
            parityprob=sum(comb(m,w)*p**w*(1-p)**(m-w) for w in range(par,m+1,2))
            signedfirst=sum((Q(w,m)-p)*comb(m,w)*p**w*(1-p)**(m-w) for w in range(par,m+1,2))
            ck("literal_parity_mass",parityprob==(1+(-1)**par*(1-2*p)**m)/2)
            ck("literal_parity_first",signedfirst==(-1)**par*(-p*(1-2*p)**(m-1)-p*(1-2*p)**m)/2)
            for j in ('plus','minus','T'):
                s2,a2,_=orbit_moments(m,p,par,j,lo,hi)
                # A finite check with ample slack, not the proof of uniform asymptotics.
                ck("larger_exact_block_s",4*s2<=1+Q(64,m))
                ck("larger_exact_block_a",8*a2<=1+Q(64,m))
                worst_s=max(worst_s,m*(4*s2-1))
                worst_a=max(worst_a,m*(8*a2-1))
records["max_finite_m_times_4s_minus_1"]=str(worst_s)
records["max_finite_m_times_8a_minus_1"]=str(worst_a)

# Product-bank load calculation, including literal diagonal and independent-label terms.
for m in [4,5]:
    lo,hi=2,m-2
    lam=Q(1,4)
    for p in (Q(1,4),Q(1,2),Q(3,4)):
        mass=[p**wt(x)*(1-p)**(m-wt(x)) for x in masks(m)]
        for par0,par1 in product((0,1),repeat=2):
            for j in ('plus','minus','T'):
                states=[[x for x in masks(m) if lo<=wt(x)<=hi and wt(x)%2==par] for par in (par0,par1)]
                rows=defaultdict(Q);diag=defaultdict(Q)
                for x,y in product(*states):
                    for (u,p0),(v,p1) in product(kernel(m,x,j).items(),kernel(m,y,j).items()):
                        w=mass[x]*mass[y]*p0*p1
                        rows[u,v]+=w;diag[u,v]+=w*w
                ans=Q();sl=Q();al=Q()
                for u,v in product(masks(m),repeat=2):
                    d=mass[u]*mass[v]
                    sl+=rows[u,v]**2/d;al+=diag[u,v]/d
                    ans+=(lam*(1-lam)*diag[u,v]+lam*lam*rows[u,v]**2)/d
                s0,a0,_=orbit_moments(m,p,par0,j,lo,hi)
                s1,a1,_=orbit_moments(m,p,par1,j,lo,hi)
                ck("literal_tensorized_load_s",sl==s0*s1)
                ck("literal_tensorized_load_a",al==a0*a1)
                ck("literal_independent_label_second_moment",ans==lam*(1-lam)*a0*a1+lam*lam*s0*s1)

# Exact negative-center mean in the miniature one-bit-address construction (no balancing).
for p in ps:
    probs=[1-p,p]
    total=Q();cnt=0
    for PA in product((0,1),repeat=2):
        for PB in product((0,1),repeat=2):
            for theta in masks(4):
                z=Q()
                for X,Y in product((0,1),repeat=2):
                    alpha=2*X+PA[X];beta=2*PB[Y]+Y
                    if alpha==beta and (theta>>alpha)&1:z+=probs[X]*probs[Y]
                total+=z;cnt+=1
    ck("literal_negative_center_mean",total/cnt==Q(1,8))

# Exact AND block lift and literal k-meet, k-join on actual labels.
def KL(k):
    p=Q(k,k+1);L=1
    while p**L>Q(1,2):L+=1
    return L,p
def kj(x,y):
    # meet and join in the k-labeled domain
    M=tuple(a if a==b else 0 for a,b in zip(x,y))
    J=tuple(a if a==b or b==0 else b if a==0 else 0 for a,b in zip(x,y))
    return M,J
def support(x):return sum(1<<i for i,z in enumerate(x) if z)
for k in range(1,10):
    L,p=KL(k)
    bp=p**L
    ck("AND_bias",Q(1,4)<=bp<=Q(1,2))
    ck("AND_minimal_block",L==1 or p**(L-1)>Q(1,2))
    if L<=9:
        total=Q()
        for z in masks(L):
            orig=p**wt(z)*(1-p)**(L-wt(z))
            rebuilt=bp if z==(1<<L)-1 else (1-bp)*(orig/(1-bp))
            ck("literal_AND_mixture",rebuilt==orig)
            total+=rebuilt
            # any particular labeling with this support under random orthant
            ck("literal_uniform_k_domain_probability",rebuilt/(k**wt(z))==Q(1,(k+1)**L))
        ck("literal_AND_probability_normalization",total==1)
for k in (1,2,3,4,8):
    L,p=KL(k)
    d,P,Pmax,f,_=hard(1,481+k);n=L*d;full=(1<<n)-1;bm=(1<<L)-1
    @lru_cache(None)
    def lift(z,no=False):
        w=[wt((z>>(i*L))&bm) for i in range(d)]
        y=sum((wh==L)<<i for i,wh in enumerate(w))
        return f(y,no)+sum(P[i]*((L-1)*wh-comb(wh,2)) for i,wh in enumerate(w))
    rng=random.Random(6544+k)
    Z=list(masks(n)) if n<=12 else [rng.randrange(1<<n) for _ in range(5000)]
    R=Pmax+sum(P)*L*L
    for z in Z:
        missing=tuple(bits(full^z))
        for no in (False,True):
            zz=lift(z,no)
            ck("literal_lift_integer_range",0<=zz<=R)
            for b in missing:ck("literal_lift_monotonicity",lift(z|b,no)>=zz)
        for b,c in combinations(missing,2):
            ck("literal_lift_YES_square",lift(z|b)+lift(z|c)>=lift(z)+lift(z|b|c))
    for _ in range(2000):
        x=[rng.randrange(k+1) for i in range(n)]
        y=[rng.randrange(k+1) for i in range(n)]
        meet,join=kj(x,y)
        ck("literal_k_meet_join",lift(support(x))+lift(support(y))>=lift(support(meet))+lift(support(join)))
    # Literal nested cube restriction, exact separable correction at every logical point.
    for _ in range(24):
        sc=[rng.randrange(1<<L) for _ in range(d)]
        sc=[z if z!=bm else 0 for z in sc]
        colors=[rng.randrange(1,k+1) for _ in range(n)]
        points={};H={}
        for y in masks(d):
            S=sum((bm if (y>>i)&1 else sc[i])<<(L*i) for i in range(d))
            points[y]=tuple(colors[j] if S>>j&1 else 0 for j in range(n))
            H[y]=sum(P[i]*((L-1)*wt((S>>(L*i))&bm)-comb(wt((S>>(L*i))&bm),2)) for i in range(d))
            ck("literal_orthant_pullback",lift(S)-H[y]==f(y,False))
        for x,y in product(masks(d),repeat=2):
            meet,join=kj(points[x],points[y])
            ck("literal_nested_meet",meet==points[x&y])
            ck("literal_nested_join",join==points[x|y])
            ck("literal_correction_modularity",H[x]+H[y]==H[x&y]+H[x|y])
    f.cache_clear()
    lift.cache_clear()

print(json.dumps({"exact_checks":dict(sorted(checks.items())),
                  "total":sum(checks.values()),
                  "records":records,
                  "scope":"finite controls only; proof handles asymptotics"},
                 sort_keys=True,indent=2))
