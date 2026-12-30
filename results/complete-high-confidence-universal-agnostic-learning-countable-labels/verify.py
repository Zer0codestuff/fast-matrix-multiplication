#!/usr/bin/env python3
"""Exact finite controls: universal high-confidence countable-label theorem."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
import math,random,json,functools

checks=Counter();records={}
rng=random.Random(9214324)
def ck(key,cond):
    assert cond,key
    checks[key]+=1

# Positive graph compatibility and actual total completions on finite instances.
def graph(vals):
    return frozenset((i,y) for i,y in enumerate(vals) if y!=-1)
graphs=[graph(vals) for vals in product((-1,0,1,2),repeat=3)]
for trial in range(500):
    family=rng.sample(graphs,1+rng.randrange(12))
    union=frozenset().union(*family)
    compatible=len({i for i,y in union})==len(union)
    pairwise=all(len({i for i,y in a|b})==len(a|b) for a,b in combinations(family,2))
    ck('pairwise_partial_compatibility_joint_total',pairwise==compatible)
    if compatible:
        out=[0]*3
        for i,y in union:out[i]=y
        G=graph(out)
        for g in family:ck('literal_actual_total_extension',g<=G)
    for a,b in combinations(family,2):
        bad=[(i,y,z) for i,y in a for j,z in b if i==j and y!=z]
        if bad:
            i,y,z=bad[0]
            ca=[g for g in family if (i,y) in g];cb=[g for g in family if (i,z) in g]
            ck('incompatible_open_positive_cylinders',a in ca and b in cb and
                 all(ga!=gb for ga in ca for gb in cb))

# Actual complete finite binary trees with unique instances at nodes.
# Given a prediction at every node, among the remaining paths exactly
# one continuation is correct on all future nodes.
for d in range(1,9):
    for trial in range(10):
        pred=[rng.randrange(2) for _ in range((1<<d)-1)]
        for dep in range(d):
            for prefix in product((0,1),repeat=dep):
                v=0
                for bit in prefix:v=2*v+1+bit
                good=0
                for tail in product((0,1),repeat=d-dep):
                    k=v;ok=True
                    for bit in tail:
                        if pred[k]!=bit:ok=False
                        k=2*k+1+bit
                    good+=ok
                    checks['literal_finite_path_extensions']+=1
                ck('only_one_entire_correct_continuation',good==1)

# True Bayes-score and empirical candidate selection on small rational laws.
for trial in range(1500):
    X=3;Y=4
    atoms=list(product(range(X),range(Y)))
    w=[rng.randrange(1,31) for _ in atoms];W=sum(w)
    w2=w[:];a,b=rng.sample(range(len(w)),2);w2[a]+=1;w2[b]-=1
    H=rng.sample(list(product(range(Y),repeat=X)),8)
    optvec=tuple(max(range(Y),key=lambda y:w[x*Y+y]) for x in range(X))
    H.append(optvec)
    score=lambda h,p:Q(sum(p[x*Y+y] for x,y in enumerate(h)),W)
    scores=[score(h,w) for h in H];emp=[score(h,w2) for h in H]
    opt=max(scores);first=scores.index(opt);t=Q(2,W)
    if all(opt-scores[j]>2*t for j in range(first)):
        ck('actual_finite_candidate_dev_event',all(abs(p-q)<=t/2 for p,q in zip(scores,emp)))
        chosen=next(j for j in range(len(H)) if emp[j]>=max(emp)-t)
        ck('actual_first_near_emp_figure_is_true_Bayes',chosen==first and scores[chosen]==score(optvec,w))
    # A finite prefix below the full optimum, then an arbitrary finite
    # modification above it (actual comparator misspec).
    comp=max(scores[:4])
    if opt-comp>2*t:
        chosen=next(j for j in range(len(H)) if emp[j]>=max(emp)-t)
        ck('actual_misspec_candidate_beats_in_class',scores[chosen]>comp)

# Actual noisy-tree stage laws, exact multinomial testing and prefix
# domination. Each case tests a rational candidate law on the current
# two labels plus a common past/base. No floating approximations.
def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):yield (i,)+tail
def multi(cts):
    n=sum(cts);r=1
    for a in cts:r*=math.comb(n,a);n-=a
    return r
for n,p,eps,k in ((4,Q(1,8),Q(1,16),16),
                   (8,Q(1,4),Q(1,16),16),
                   (12,Q(1,8),Q(1,16),16),
                   (20,Q(1,8),Q(1,16),16),
                   (32,Q(1,8),Q(1,16),16),
                   (64,Q(1,8),Q(1,16),16)):
    # 2/3 <= log(2), sufficient to certify KL <= lambda/16.
    ck('exact_KL_bound_in_confidence_units',16*n*p*eps**2<=Q(k,24))
    C0=(1-p,p*(Q(1,2)+eps),p*(Q(1,2)-eps))
    C1=(C0[0],C0[2],C0[1])
    err0=err1=Q(0);overlap=Q(0);mass0=mass1=Q(0)
    # randomized test depending on the actual count vector
    for cts in comps(n,3):
        v0=multi(cts)*math.prod(t**a for t,a in zip(C0,cts))
        v1=multi(cts)*math.prod(t**a for t,a in zip(C1,cts))
        mass0+=v0;mass1+=v1;overlap+=min(v0,v1)
        prob_label1=Q(1+(cts[0]+2*cts[1]+3*cts[2])%5,6)
        err0+=v0*prob_label1;err1+=v1*(1-prob_label1)
        checks['exact_stage_likelihood_count_cells']+=1
    ck('exact_two_law_mass',mass0==mass1==1)
    ck('actual_testing_sum_exceeds_overlap',err0+err1>=overlap)
    ck('actual_testing_exceeds_BH_floor',overlap>=Q(1,2)*Q(1,2)**(k//16))
    chosen=int(err1>err0)
    C=(C0,C1)[chosen];err=(err0,err1)[chosen]
    ck('literal_selected_branch_testing_floor',err>=Q(1,4)*Q(1,2)**(k//16))
    tau=Q(1,64*n)
    final=(C[0]-tau,C[1],C[2],tau)
    err_final=Q(0)
    for cts in comps(n,3):
        mass=multi(cts)*math.prod(t**a for t,a in zip(final[:3],cts))
        old=multi(cts)*math.prod(t**a for t,a in zip(C,cts))
        ck('actual_multinomial_prefix_domination',
            mass>=old*(1-2*tau)**n>=old*Q(3,4))
        prob_label1=Q(1+(cts[0]+2*cts[1]+3*cts[2])%5,6)
        err_final+=mass*(prob_label1 if chosen==0 else 1-prob_label1)
    ck('actual_fixed_law_testing_probability_lower',
        err_final>=Q(3,4)*err>=Q(3,16)*Q(1,2)**(k//16)>Q(1,2)**k)
    ck('actual_stage_nonBayes_gap',abs(C[1]-C[2])==2*p*eps)
    records[f'testing_n{n}']={'overlap':str(overlap),'final_floor':str(err_final)}

# Pseudo-cubes with genuinely nonbinary labels: all strings not summing to
# 0 mod 3. Every one-coordinate fiber has exactly two members, and after
# arbitrary observed-coordinate conditioning no unseen label has >1/2.
for d in range(2,6):
    C=[v for v in product(range(3),repeat=d) if sum(v)%3!=0]
    for v in C:
        for i in range(d):
            neigh=[u for u in C if u[i]!=v[i] and all(u[j]==v[j] for j in range(d) if j!=i)]
            ck('actual_nonbinary_pseudocube_one_coordinate_neighbor',bool(neigh))
    for mask in range(1<<d):
        seen=[i for i in range(d) if (mask>>i)&1]
        fibers={}
        for v in C:
            fibers.setdefault(tuple(v[i] for i in seen),[]).append(v)
        for F in fibers.values():
            for i in range(d):
                if i not in seen:
                    counts=Counter(v[i] for v in F)
                    ck('actual_conditional_unseen_coordinate_max_half',2*max(counts.values())<=len(F))
    if d>4:continue
    n=min(d,3);p=Q(1,8);pidx=[1-p]+[p/d]*d
    total=Q(0);emean=Q(0);trigger=Q(0)
    byvec={v:Q(0) for v in C}
    for tup in product(range(d+1),repeat=n):
        mass=math.prod(pidx[i] for i in tup)/len(C)
        seen=sorted({i-1 for i in tup if i})
        for v in C:
            F=[u for u in C if all(u[i]==v[i] for i in seen)]
            # actual sample-dependent modal prediction of the conditional
            # coordinate label, tie-broken by smallest label
            pred=tuple(min(range(3),key=lambda y:(-sum(u[i]==y for u in F),y)) for i in range(d))
            frac=Q(sum(a!=b for a,b in zip(v,pred)),d)
            total+=mass;emean+=mass*frac
            if frac>=Q(1,4):
                trigger+=mass
                byvec[v]+=mass*len(C)
            checks['actual_pseudocube_training_tapes']+=1
    ck('exact_pseudocube_experiment_mass',total==1)
    ck('d_sparse_sampling_guard',n*p<=Q(d,8))
    ck('actual_pseudocube_mean_error',emean>=Q(7,16))
    ck('actual_pseudocube_probability_not_expected_only',trigger>=Q(1,4))
    ck('actual_fixed_pseudocube_target_extraction',max(byvec.values())>=trigger)
    records[f'cube_d{d}']={'mean':str(emean),'trigger':str(trigger)}

# Actual diagonal sampling budget guards and Bernoulli dominance.
for initial in (17,1024,10**18):
    n=initial;p=Q(1,64)
    for step in range(8):
        nextp=min(p/2,Q(1,128*n))
        tau=2*nextp
        ck('future_mass_and_atom_dominance_guard',tau<=Q(1,64*n)
              and 1-2*n*tau>=Q(3,4) and p<=Q(1,64))
        ck('geometric_probability_tail_guard',nextp<=p/2)
        p=nextp;n=3*n+1

# Actual conditional losses, all hybrids, empirical relative-loss UCB.
# All arithmetic exact, including comparisons of square-root expressions.
def sign(x):
    return (x>0)-(x<0)
def cmp_sqrt_diff(x,y,d):
    """Sign of sqrt(x) - sqrt(y) - d with rational nonnegative x,y."""
    assert x>=0 and y>=0
    if d<0:return -cmp_sqrt_diff(y,x,-d)
    if x<y:return -1
    if x==y:return -sign(d)
    if d==0:return 1
    c=x-y-d*d
    if c<0:return -1
    if c==0:return 0 if y==0 else -1
    return sign(c*c-4*d*d*y)
def radical_cmp(A,X,B,Y):
    """Compare A+sqrt(X) vs B+sqrt(Y)."""
    return cmp_sqrt_diff(X,Y,B-A)
def abs_sqrt_bound(x,base,rad):
    return x<=base or (x-base)**2<=rad
def radius(v,A):return (6*A,16*v*A)   # 6A + sqrt(16 v A)
def risk(h,atoms,P):return sum(w for (x,y),w in zip(atoms,P) if h[x]!=y)

cases=[]
# A canonical case where plurality actually predicts a wrong label even
# though 60/64 are Bayes-exact: the 60 Bayes labels are tied; 4 bad votes
# concentrate on a distinct non-Bayes label. Hybrid oracle variance is tiny.
B=64;X=2;K=63
bank=[(i,0) for i in range(60)]+[(62,1)]*4
cond=[([Q(1,60)]*60+[Q(0)]*3),
      ([Q(3,4),Q(1,4)]+[Q(0)]*61)]
cases.append((bank,(Q(1,2),Q(1,2)),cond,tuple(range(60)),Q(1,8)))
for trial in range(400):
    B=rng.choice((4,8,12,16,24,32));X=2+rng.randrange(3)
    K=rng.choice((3,5,9,20,B+3))
    bank=[tuple(rng.randrange(K) for _ in range(X)) for _ in range(B)]
    px=[rng.randrange(1,8) for _ in range(X)];px=tuple(Q(v,sum(px)) for v in px)
    conditional=[]
    for x in range(X):
        row=[rng.randrange(0,6) for _ in range(K)]
        if sum(row)==0:row[0]=1
        conditional.append([Q(w,sum(row)) for w in row])
    tau=rng.choice((Q(1,2),Q(1,4),Q(1,8),Q(1,16)))
    good=list(range(B));rng.shuffle(good)
    gamma=rng.randrange(1+math.floor(tau*B/2))
    good=tuple(good[gamma:])
    cases.append((bank,px,conditional,good,tau))

for index,(bank,px,cond,good,tau) in enumerate(cases):
    B=len(bank);X=len(px);K=len(cond[0])
    atoms=[(x,y) for x in range(X) for y in range(K) if cond[x][y]>0]
    P=[px[x]*cond[x][y] for x,y in atoms]
    ck('literal_conditional_distribution_normalizes',sum(P)==1)
    gap=lambda x,y:max(cond[x])-cond[x][y]
    pstar=[max(row) for row in cond]
    excess=[sum(px[x]*gap(x,h[x]) for x in range(X)) for h in bank]
    maxgood=max(excess[j] for j in good)
    ck('physical_good_voter_count',B-len(good)<=tau*B/2)
    plurality=[];vote=[]
    for x in range(X):
        c=Counter(h[x] for h in bank)
        y=min(c,key=lambda y:(-c[y],y))
        plurality.append(y);vote.append(Q(c[y],B))
        ck('actual_plurality_vote_floor',vote[-1]>=Q(1,B))
        if vote[-1]>=tau:
            goodvote=sum(bank[j][x]==y for j in good)
            ck('physical_high_vote_good_count',goodvote>=tau*B/2)
            ck('actual_pointwise_high_region_regret',
               gap(x,y)<=Q(2,tau*B)*sum(gap(x,bank[j][x]) for j in good))
        else:
            cgood=Counter(bank[j][x] for j in good)
            ck('actual_good_low_region_label_fraction',Q(max(cgood.values()),len(good))<=2*tau)
            av=sum(cond[x][bank[j][x]] for j in good)/len(good)
            ck('actual_low_region_good_accuracy',av<=2*tau)
    plurality=tuple(plurality)
    low=sum(px[x]*pstar[x] for x in range(X) if vote[x]<tau)
    ck('exact_low_region_Bayes_mass_bound',low<=2*tau+maxgood)
    ref_r=risk(plurality,atoms,P)
    bayes=sum(px[x]*(1-pstar[x]) for x in range(X))
    hs=[];Vs=[];mus=[]
    for j in range(B):
        h=tuple(plurality[x] if vote[x]>=tau else bank[j][x] for x in range(X))
        hs.append(h)
        ex=risk(h,atoms,P)-bayes
        if j in good:
            ck('actual_good_hybrid_excess_bound',ex<=(2/tau+1)*maxgood)
        differences=[int(h[x]!=y)-int(plurality[x]!=y) for x,y in atoms]
        mu=sum(w*z for z,w in zip(differences,P))
        V=sum(w*z*z for z,w in zip(differences,P))
        ck('actual_relative_loss_difference',mu==risk(h,atoms,P)-ref_r)
        ck('actual_low_region_validation_second_moment',V<=2*low<=4*tau+2*maxgood)
        mus.append(mu);Vs.append(V)
    if index==0:
        ck('plurality_can_fail_even_Bayes_exact_good_voters',all(excess[j]==0 for j in good)
                and ref_r>bayes)
        ck('literal_low_vote_hybrid_recovers_Bayes',risk(hs[0],atoms,P)==bayes and low==Q(1,120))
        records['Bayes_tie_plurality_counterexample']={'B':B,'good':len(good),'ref_excess':str(ref_r-bayes),'good_hybrid_variance':str(Vs[0])}
    # Actual finite validation score table and UCB choice (one level plus
    # the reference). Condition on the exact rational Bernstein premises;
    # then compare radical UCB scores without rounding or floats.
    n=5+rng.randrange(5)
    A=rng.choice((Q(1,20),Q(1,10),Q(1,4),Q(1,3)))
    for trial in range(4):
        weighted=list(zip(atoms,P))
        den=math.lcm(*(w.denominator for w in P))
        W=[int(w*den) for w in P]
        tapes=[]
        for _ in range(n):
            t=rng.randrange(den);cum=0
            for z,w in zip(atoms,W):
                cum+=w
                if t<cum:
                    tapes.append(z);break
        feasible=True;scores=[(Q(0),Q(0),Q(0),Q(0),Q(0))]
        for h,mu,V in zip(hs,mus,Vs):
            ds=[int(h[x]!=y)-int(plurality[x]!=y) for x,y in tapes]
            mhat=Q(sum(ds),n);vhat=Q(sum(d*d for d in ds),n)
            rb,rr=radius(vhat,A)
            scores.append((mhat+rb,rr,mu,V,mhat))
            b1=abs_sqrt_bound(abs(mhat-mu),Q(4,3)*A,2*V*A)
            b2=abs_sqrt_bound(abs(vhat-V),Q(2,3)*A,2*V*A)
            if not (b1 and b2):feasible=False
            if b1 and b2:
                ck('actual_empirical_Bernstein_second_moment_transfer',V<=2*vhat+Q(10,3)*A
                                         and vhat<=Q(3,2)*V+Q(5,3)*A)
                ck('exact_radical_empirical_radius_controls_mean',abs_sqrt_bound(abs(mhat-mu),rb,rr))
                ck('exact_radical_oracle_radius_from_true_second_moment',
                   radical_cmp(rb,rr,16*A,256*V*A)<=0)
        if feasible:
            # scores are (base, squared radical, true mean, V, empirical mean).
            chosen=min(range(len(scores)),key=functools.cmp_to_key(
                 lambda i,j:radical_cmp(scores[i][0],scores[i][1],scores[j][0],scores[j][1])))
            true_ch=scores[chosen][2]
            ck('actual_relative_UCB_no_worse_than_reference',true_ch<=0)
            for i,(base,rad,mu,V,mhat) in enumerate(scores):
                rb=base-mhat
                # (r_f=rb+sqrt(rad)), oracle pays two radii.
                ck('exact_actual_UCB_oracle_only_radius',
                   abs_sqrt_bound(max(Q(0),true_ch-mu),2*rb,4*rad))
                ck('actual_UCB_upper_confidence_direction',
                   radical_cmp(mu,Q(0),base,rad)<=0)
            checks['all_candidates_Bernstein_event_score_tables']+=1

# Exact scalar comparisons, dyadic grid and probability algebra.
for xnum,ynum in product(range(16),repeat=2):
    x=Q(xnum,9);y=Q(ynum,9)
    for d in (Q(-2),Q(-1,3),0,Q(1,3),Q(2)):
        # Test anti-symmetry and equal-radicand behavior; squares also
        # supply rational exact comparisons to evaluate independently.
        ck('radical_comparator_antisymmetry',cmp_sqrt_diff(x,y,d)==-cmp_sqrt_diff(y,x,-d))
        if math.isqrt(xnum)**2==xnum and math.isqrt(ynum)**2==ynum:
            ck('exact_radical_comparator_on_rational_roots',
                cmp_sqrt_diff(x,y,d)==sign(Q(math.isqrt(xnum)-math.isqrt(ynum),3)-d))
for B in (1,2,3,7,8,23,64,256):
    L=(B-1).bit_length()
    for l in range(1,L+6):
        tau=Q(1,2**l)
        if l>L:ck('grid_omitted_scale_means_empty_low_region',tau<Q(1,B))
    s=sum(Q(1,(l+1)**2) for l in range(1,L+1))
    ck('exact_summable_level_weights',s<1 or L==0)
for B in (4,8,16,32):
    for l in range(1,5):
        tau=Q(1,2**l)
        # q=2^(-8/tau) is a rational example smaller-exponent
        # surrogate for the true q<=exp(-8/tau); verify actual tail and
        # the conservative combinatorial bound at literal counts.
        q=Q(1,2**int(8/tau))
        k=math.ceil(tau*B/2)
        bad=sum(Q(math.comb(B,j))*q**j*(1-q)**(B-j) for j in range(k,B+1))
        ck('exact_independent_bad_fraction_binomial_tail',
           bad<=2**B*q**k<=Q(1,2)**(3*B))

print(json.dumps({'checks':dict(sorted(checks.items())),
          'total_exact_checks':sum(checks.values()),'records':records},sort_keys=True,indent=2))
