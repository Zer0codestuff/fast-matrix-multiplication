#!/usr/bin/env python3
"""Exact finite controls for the dimension-one universal ERM spectrum."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter
import math
import json
import random

checks = Counter()
records = {}

def ck(name, condition):
    assert condition, name
    checks[name] += 1

class Physical:
    def __init__(self, sizes):
        self.sizes = tuple(sizes)
        self.hyp = [(j, i, mask)
                    for j, (m,k) in enumerate(sizes)
                    for i in range(m)
                    for mask in range(1 << k)]
        self.points = [('d', -1, -1)]
        for j,(m,k) in enumerate(sizes):
            self.points.extend(('a',j,i) for i in range(m))
            self.points.extend(('b',j,t) for t in range(k))
        self.output = {}
        for hi,(j,i,mask) in enumerate(self.hyp):
            for x in self.points:
                t,b,l = x
                if t=='d' or (t=='a' and (b,l)!=(j,i)):
                    y=0
                elif t=='b' and b==j and ((mask >> l)&1):
                    y=1
                else:
                    y=hi+2
                self.output[hi,x]=y
        self.last = len(sizes)-1

    def bank(self,hi):
        return self.hyp[hi][0]

    def tie_key(self,hi):
        j,i,mask=self.hyp[hi]
        return (j,i,mask.bit_count(),mask)

    def masses(self,atoms,weights):
        p={z:w for z,w in zip(atoms,weights)}
        p0=lambda x,y:p.get((x,y),0)
        A=sum(p0(x,0) for x in self.points if x[0]!='b')
        a={(j,i):p0(('a',j,i),0) for j,(m,k) in enumerate(self.sizes)
           for i in range(m)}
        w={(j,t):p0(('b',j,t),1) for j,(m,k) in enumerate(self.sizes)
           for t in range(k)}
        c=[sum(p0(x,hi+2) for x in self.points
               if self.output[hi,x]==hi+2)
           for hi in range(len(self.hyp))]
        F=[sum(weight for (x,y),weight in zip(atoms,weights)
               if self.output[hi,x]==y)
           for hi in range(len(self.hyp))]
        for hi,(j,i,mask) in enumerate(self.hyp):
            g=A-a[j,i]+sum(w[j,k] for k in range(self.sizes[j][1])
                             if (mask>>k)&1)+c[hi]
            ck('literal_agreement_decomposition',F[hi]==g)
        ck('private_mass_disjoint',sum(c)<=sum(weights))
        ck('anchor_rich_mass_disjoint',sum(a.values())+sum(w.values())<=sum(weights))
        return A,a,w,c,F

    def verify_dimension(self):
        for x in self.points:
            out=Counter(self.output[hi,x] for hi in range(len(self.hyp)))
            ck('single_shared_label',sum(v>1 for v in out.values())<=1)
            for hi in range(len(self.hyp)):
                y=self.output[hi,x]
                if y>=2:
                    ck('literal_private_label',y==hi+2 and out[y]==1)
        for j,(m,k) in enumerate(self.sizes):
            traces={}
            for hi,(jj,i,mask) in enumerate(self.hyp):
                if jj!=j or i!=0:continue
                trace=tuple(int(self.output[hi,('b',j,t)]==1) for t in range(k))
                expected=tuple((mask>>t)&1 for t in range(k))
                ck('all_graph_shatter_traces',trace==expected)
                traces[trace]=1
            ck('full_graph_cube',len(traces)==2**k)
        # For a realized pair of point coordinates, every value pair with a
        # private label has degree 0 in the other coordinate's move.
        for x,x2 in combinations(self.points,2):
            pairset={(self.output[hi,x],self.output[hi,x2])
                     for hi in range(len(self.hyp))}
            p0=Counter(a for a,b in pairset)
            p1=Counter(b for a,b in pairset)
            for a,b in pairset:
                if a>=2:ck('literal_second_coordinate_DS_obstruction',p0[a]==1)
                if b>=2:ck('literal_second_coordinate_DS_obstruction',p1[b]==1)
            akeys=[a for a in p0 if p0[a]>=2]
            bkeys=[b for b in p1 if p1[b]>=2]
            ck('no_two_coordinate_Natarajan_cube',len(akeys)<=1 or len(bkeys)<=1)
        ck('nontrivial_class',len(set(tuple(self.output[hi,x] for x in self.points)
                                     for hi in range(len(self.hyp))))>=2)

# Exact class-identity controls, including arbitrary private-label observations.
rng=random.Random(763214)
for sizes in (((2,3),(3,2),(1,1)),((1,4),(2,2),(2,1)),
              ((3,2),(1,3),(1,2)),((2,2),(1,2),(1,1))):
    c=Physical(sizes)
    c.verify_dimension()
    active=[x for x in c.points if x[1]!=c.last]
    labels=[0,1]+[hi+2 for hi in range(len(c.hyp)) if c.bank(hi)!=c.last]+[1000000]
    universe=[(x,y) for x in active for y in labels]
    for trial in range(100):
        atoms=rng.sample(universe,min(len(universe),20+trial%13))
        weights=[rng.randrange(1,11) for _ in atoms]
        A,a,w,priv,F=c.masses(atoms,weights)
        ck('actual_reserve_baseline',all(F[hi]==A for hi in range(len(c.hyp))
                                         if c.bank(hi)==c.last))
        if max(F)==A:
            for j,(m,k) in enumerate(sizes):
                W=sum(w[j,t] for t in range(k))
                for i in range(m):
                    hi=c.hyp.index((j,i,(1<<k)-1))
                    ck('replicated_anchor_guard_arbitrary',a[j,i]>=W+priv[hi])
                ck('bank_mass_guard_arbitrary',m*W<=sum(a[j,i] for i in range(m)))
        else:
            ck('finite_optimum_above_baseline',max(F)>A)
            ck('finite_optimum_outside_reserve',all(c.bank(hi)!=c.last
                 for hi in range(len(F)) if F[hi]==max(F)))

# Exact multinomial empirical distributions with physical labels.
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail

def multinomial(n,cts):
    out=1
    for v in cts:
        out*=math.comb(n,v)
        n-=v
    return out

c=Physical(((2,2),(1,2),(1,1)))
d=('d',-1,-1)
a00=('a',0,0);a01=('a',0,1);a10=('a',1,0)
b00=('b',0,0);b01=('b',0,1);b10=('b',1,0);b11=('b',1,1)
hpriv=c.hyp.index((0,0,1))
hpriv2=c.hyp.index((1,0,0))
ck('private_fixture_actual_labels',c.output[hpriv,a00]==hpriv+2 and c.output[hpriv2,b10]==hpriv2+2)
cases=[
 ('deterministic_gap',{(d,0):5,(a00,0):4,(a01,0):4,(a10,0):2,
                       (b00,1):1,(b01,1):2,(b10,1):1,(b11,1):1}),
 ('deterministic_equal',{(d,0):4,(a00,0):3,(a01,0):3,(a10,0):2,
                         (b00,1):1,(b01,1):2,(b10,1):1,(b11,1):1}),
 ('private_and_noise',{(d,0):4,(a00,0):6,(a01,0):5,(a10,0):4,
                       (b00,1):2,(b01,1):2,(b10,1):1,(b11,1):1,
                       (a00,hpriv+2):1,(b10,hpriv2+2):1,(b01,0):3,(d,1):2}),
 ('above_baseline',{(d,0):1,(a00,0):1,(a01,0):2,(a10,0):1,
                     (b00,1):3,(b01,1):4,(b10,1):1,(b11,1):1}),
]
for name,P in cases:
    atoms=tuple(P)
    weights=tuple(P.values());D=sum(weights)
    A,a,w,priv,F=c.masses(atoms,weights)
    optimum=max(F)
    ck('fixture_expected_regime', (optimum>A)==(name=='above_baseline'))
    for j,(m,k) in enumerate(c.sizes):
        W=sum(w[j,t] for t in range(k))
        if optimum==A:
            for i in range(m):
                hi=c.hyp.index((j,i,(1<<k)-1))
                ck('replicated_anchor_guard_physical',a[j,i]>=W+priv[hi])
    for n in range(1,5 if len(atoms)>9 else 7):
        total=0
        e_worst=e_canon=0
        EZ=[Q(0) for _ in c.sizes]
        EZ2=[Q(0) for _ in c.sizes]
        EA2=[Q(0) for _ in c.sizes]
        EC2=Q(0)
        for cts in compositions(n,len(atoms)):
            mass=multinomial(n,cts)*math.prod(p**k for p,k in zip(weights,cts))
            total+=mass
            An,an,wn,cn,Fn=c.masses(atoms,cts)
            max_emp=max(Fn);best=[hi for hi in range(len(Fn)) if Fn[hi]==max_emp]
            canon=min(best,key=c.tie_key)
            g_worst=max(optimum-F[hi] for hi in best)
            e_worst+=mass*g_worst
            e_canon+=mass*(optimum-F[canon])
            ck('entire_actual_empirical_tie_set',len(best)>=1 and max_emp>=An)
            ck('late_reserve_actual_emp_score',all(Fn[hi]==An for hi in range(len(Fn))
                  if c.bank(hi)==c.last))
            dz=[sum(abs(Q(wn[j,t],n)-Q(w[j,t],D)) for t in range(k))
                for j,(m,k) in enumerate(c.sizes)]
            da={ji:abs(Q(an[ji],n)-Q(v,D)) for ji,v in a.items()}
            dp=[abs(Q(cn[hi],n)-Q(priv[hi],D)) for hi in range(len(F))]
            for j,(m,k) in enumerate(c.sizes):
                EZ[j]+=mass*dz[j]
                EZ2[j]+=mass*dz[j]**2
                EA2[j]+=mass*max(da[j,i] for i in range(m))**2
            EC2+=mass*max(dp)**2
            if optimum==A:
                for hi in best:
                    j,i,mask=c.hyp[hi]
                    excess=Q(A-F[hi],D)
                    ck('all_actual_erm_ties_pointwise_ledger',
                        0<=excess<=da[j,i]+dp[hi]+dz[j])
                if name.startswith('deterministic'):
                    for j,(m,k) in enumerate(c.sizes):
                        bcount=sum(wn[j,t] for t in range(k))
                        hi_list=[hi for hi in range(len(Fn)) if c.bank(hi)==j]
                        ck('bank_max_gain_exact',max(Fn[hi] for hi in hi_list)-An
                            ==bcount-min(an[j,i] for i in range(m)))
                    j,i,mask=c.hyp[canon]
                    observed=sum(1<<t for t in range(c.sizes[j][1]) if wn[j,t]>0)
                    ck('canonical_min_subset_is_observed_rich_set',mask==observed)
                    if c.bank(canon)!=c.last:
                        ck('exact_selected_population_deficit',
                            A-F[canon]==a[j,i]-sum(w[j,t] for t in range(c.sizes[j][1])
                                                   if (mask>>t)&1))
        ck('exact_multinomial_mass_normalization',total==D**n)
        ck('canonical_vs_worst_expected_excess',0<=e_canon<=e_worst<=D**(n+1))
        for j,(m,k) in enumerate(c.sizes):
            W=sum(w[j,t] for t in range(k));U=sum(a[j,i] for i in range(m))
            ck('exact_rich_first_moment_bound',EZ[j]/total<=2*Q(W,D))
            ck('exact_rich_second_moment_bound',EZ2[j]/total<=Q(k*W,D*n))
            ck('exact_anchor_max_squared_bound',EA2[j]/total<=Q(U,D*n))
        ck('exact_private_max_squared_bound',EC2/total<=Q(sum(priv),D*n))
        records[f'{name}_n{n}']={'worst_expected':str(Q(e_worst,D**(n+1))),
                               'canonical_expected':str(Q(e_canon,D**(n+1)))}

# Admissible profiles at q_j=4^j. Use every possible drop/stay schedule
# through 8 levels; each adjacent factor lies in [1/2,1].
for bits in product((0,1),repeat=8):
    r=Q(1)
    rows=[]
    for j,b in enumerate(bits,1):
        q=4**j
        r/=2**b
        K=int(q*r);M=math.ceil(1/r)
        ck('integer_profile_guards',K>=2 and M>=1/r and M<=2/r and K*M>=q//2)
        ck('reciprocal_and_square_profile_ledger',Q(1,M)<=r and Q(K,M)<=q*r*r)
        if rows:
            qp,rp,Kp,Mp=rows[-1]
            ck('monotone_admissible_profile',r<=rp and q*r*r>=qp*rp*rp)
        rows.append((q,r,K,M))
    for q,r,_,_ in rows:
        for qp,rp,Kp,Mp in rows:
            if qp<=q:
                ck('early_split_algebra',Q(Kp,Mp*q)<=r*r)
            else:
                ck('late_split_algebra',Q(1,Mp)<=r)
    for q,r,K,M in rows:
        for beta in (Q(1,64),Q(1,1024),Q(1,131072)):
            ep=Q(1,K*K)
            W=beta/(1+M*(1+ep))
            n=int(K/(8*W))
            ck('lower_budget_and_rate_scale_exact',
                M*(1+ep)*W+W==beta and n>=q and W>=beta*r/6 and
                Q(K,8)-W<=n*W<=Q(K,8) and n*ep*W/2<=Q(1,16*K))

# Physical multinomial occupancy and count-comparison controls.
# These are exact probabilities, no Monte Carlo. The comparison experiment
# replaces the two categories by their common average, with the same total.
small_prob=[]
for K in (16,32,64,128,256):
    D=16*K*K
    b=K*K
    a=K*K+1
    c0=D-a-b
    n=2*K                  # exactly K/(8W) for W=1/16
    bp=[b**i for i in range(K//2+1)]
    ap=[a**i for i in range(K//2+1)]
    cp=[c0**i for i in range(n+1)]
    numerator=0
    for i in range(1,K//2+1):  # actual B count, at most K/2
        for j in range(i):    # distinguished anchor count strictly smaller
            numerator+=math.comb(n,i)*math.comb(n-i,j)*bp[i]*ap[j]*cp[n-i-j]
            checks['actual_joint_multinomial_count_cells']+=1
    true_event=Q(numerator,D**n)
    D2=2*D;u=a+b;c2=2*c0
    tie=0
    for t in range(n//2+1):
        tie+=math.comb(n,2*t)*math.comb(2*t,t)*u**(2*t)*c2**(n-2*t)
        checks['exact_balanced_tie_count_cells']+=1
    tie=Q(tie,D2**n)
    tv=Q(n,2*D)
    sym_lower=(1-tie)/2-tv-Q(1,4)
    ck('true_joint_event_exceeds_symmetry_tv_markov_bound',true_event>=sym_lower)
    ck('nonvanishing_true_joint_probability',true_event>Q(1,4))
    ck('actual_product_tv_bound',tv<=Q(1,16*K))
    small_prob.append({'K':K,'n':n,'event_floor_ppm':int(true_event*1000000),
                       'balanced_tie_floor_ppm':int(tie*1000000)})
records['exact_joint_probabilities']=small_prob

print(json.dumps({'checks':dict(sorted(checks.items())),
                  'total_exact_checks':sum(checks.values()),
                  'records':records},sort_keys=True,indent=2))
