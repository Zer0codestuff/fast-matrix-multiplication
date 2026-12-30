#!/usr/bin/env python3
"""Exact finite controls: proper universal fast frontier."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
import json,random,math

checks=Counter();record={}
def ck(key,cond):
    assert cond,key
    checks[key]+=1

# Finite partial-agreement families. They are finite compact set toy models,
# not asserted to be actual infinite-class product closures.
def graph(vals):
    return frozenset((i,y) for i,y in enumerate(vals) if y!=-1)
graphs=[graph(v) for v in product((-1,0,1),repeat=3)]
Z=tuple(product(range(3),(0,1)))
rng=random.Random(3142718)
for trial in range(512):
    K=set(rng.sample(graphs,1+rng.randrange(len(graphs))))
    maxs={g for g in K if not any(g<h for h in K)}
    for g in K:
        fiber={v for v in K if g<=v}
        for z in Z:
            narrowed={v for v in fiber if z in v}
            if narrowed:
                fiber=narrowed
            ck('greedy_extension_fiber_nonempty',bool(fiber))
        ck('greedy_extension_unique_maximal',len(fiber)==1 and next(iter(fiber)) in maxs
                                              and g<=next(iter(fiber)))
    for g,h in combinations(sorted(maxs,key=lambda x:tuple(sorted(x))),2):
        ck('literal_two_maxima_no_common_extension',not any(g|h<=v for v in K))
        # Greedily delete unnecessary positive constraints from the union.
        B=set(g|h)
        for z in sorted(B):
            if not any(B-{z}<=v for v in K):
                B.remove(z)
        A0=B&g;A1=B&h
        ck('literal_incompatible_nonempty_witnesses',bool(A0) and bool(A1) and
            not any(A0|A1<=v for v in K))
        ck('positive_cylinders_retain_origins',g in [v for v in K if A0<=v] and
                                         h in [v for v in K if A1<=v])
        D=max(len(A0),len(A1))
        for v in K:
            e0=Q(len(A0-v),len(A0));e1=Q(len(A1-v),len(A1))
            ck('incompatible_actual_witness_error_sum',e0+e1>=Q(1,D))

# A physical finite binary tree: each finite path forces actual proper
# hypotheses on previously fixed coordinates but opposite labels cannot
# both be accepted. A randomized law's average branch charge is literal.
for d in range(1,6):
    H=[graph(v) for v in product((0,1),repeat=d)]
    for depth in range(d):
        for prefix in product((0,1),repeat=depth):
            A=graph(prefix)
            F=[h for h in H if A<=h]
            sides=[{(depth,y)} for y in (0,1)]
            for side in sides:
                ck('finite_tree_child_actual_total_witness',
                   len([h for h in F if side<=h])==2**(d-depth-1))
            for h in F:
                ck('finite_tree_actual_incompatibility',sum(int(not side<=h) for side in sides)==1)
            w=[rng.randrange(1,8) for h in F]
            errs=[sum(v for h,v in zip(F,w) if not side<=h) for side in sides]
            ck('finite_tree_integrated_output_branch_charge',max(errs)*2>=sum(w))

# Physical finite empirical scores: exact first-near-optimal rule among
# a prefix and population/empirical deviations conditional on the guard.
for trial in range(1000):
    F=[graph(v) for v in rng.sample(list(product((-1,0,1),repeat=3)),6)]
    w=[rng.randrange(1,21) for z in Z];W=sum(w)
    p=[Q(sum(wi for z,wi in zip(Z,w) if z in g),W) for g in F]
    opt=max(p);first=p.index(opt)
    # Exact rational perturbation of a probability vector, then real
    # empirical score functional on all graphs (not an independent error model).
    v=w[:];i,j=rng.sample(range(len(Z)),2);v[i]+=1;v[j]-=1
    ph=[Q(sum(wi for z,wi in zip(Z,v) if z in g),W) for g in F]
    t=Q(2,W)
    if first==0 or all(opt-p[k]>2*t for k in range(first)):
        ck('physical_finite_score_uniform_event',max(abs(a-b) for a,b in zip(p,ph))<=t/2)
        empopt=max(ph)
        selected=next(k for k in range(len(F)) if ph[k]>=empopt-t)
        ck('physical_first_near_optimal_is_actual_optimum',p[selected]==opt and selected==first)

# Exact tail risk identity on countable-domain finite truncations. The
# proper tails really match the selected all-zero agreement on the sample
# prefix, and mixture disagreement at x beyond all cutoffs is exactly one.
for weights in ((1,1,1,1),(3,2,5,7),(9,1,1),(1,3,7,9,2)):
    d=len(weights);den=sum(weights);p=[Q(w,den) for w in weights]
    for n in range(1,6):
        risk=Q(0);unique=Q(0);total=Q(0)
        for xs in product(range(d),repeat=n):
            mass=math.prod(p[i] for i in xs)
            J=max(xs)
            actual=tuple(int(i>J) for i in range(d))
            ck('tail_proper_literal_prefix',all(actual[i]==0 for i in range(J+1)))
            r=sum(q for i,q in enumerate(p) if actual[i]!=0)
            ck('tail_physical_risk_equals_index_tail',r==sum(p[J+1:]))
            risk+=mass*r;total+=mass
            for y,q in enumerate(p):
                unique+=mass*q*int(y>J)
        ck('exact_training_mass',total==1)
        ck('tail_exchangeability_exact',risk==unique and risk<=Q(1,n+1))
        record[f'tail_{d}_{den}_n{n}']=str(risk)
for L in range(1,80):
    proper_tails=[lambda x,m=m:int(x>m) for m in range(1,L+1)]
    proper_singles=[lambda x,m=m:int(x==m) for m in range(1,L+1)]
    for x in range(1,L+3):
        q=Q(sum(h(x) for h in proper_singles),L)
        ck('actual_singleton_mixture_uniform_disagreement',q==(Q(1,L) if x<=L else 0))
    ck('actual_tail_mixture_obstruction',sum(h(L+1) for h in proper_tails)==L)

# Physical private-label finite approximants: partial common agreement
# patterns of every subset are dominated by all-common, private cylinders
# are singleton. Do not equate finite projections with infinite closures.
for d in range(1,7):
    N=2**d
    H=[tuple(0 if (mask>>x)&1 else mask+1 for x in range(d)) for mask in range(N)]
    common=H[-1]
    ck('literal_all_common_maximal_extension',common==(0,)*d)
    for mask,h in enumerate(H):
        agree={x for x in range(d) if h[x]==0}
        ck('all_partial_common_traces_realized',agree=={x for x in range(d) if (mask>>x)&1})
        for x,y in enumerate(h):
            if y:
                ck('private_positive_cylinder_singleton',sum(v[x]==y for v in H)==1)
        ck('all_common_extends_partial_star_graph',all(common[x]==h[x] for x in agree))

# Pointwise domination and true randomized proper error charges on every
# finite training tape. Use deterministic labels along a selected branch.
# A finite support learner is an arbitrary function of its tape, with two
# possible proper outputs and tape-dependent internal probabilities.
for n in range(1,6):
    D0={(0,0):Q(7,8),(1,0):Q(1,8)}
    p=Q(1,16*n)
    tau=p+p/2
    H=[(0,0,0,0),(0,0,1,0)]
    atoms_prev=tuple(D0)
    def prob_output(tape):
        # Nonconstant proper randomized output law.
        return Q(1+sum(x for x,y in tape)%4,5)
    E=[Q(0),Q(0)]
    for tape in product(atoms_prev,repeat=n):
        pm=math.prod(D0[z] for z in tape)
        q=prob_output(tape)
        for y in (0,1):
            E[y]+=pm*((1-q)*int(H[0][2]!=y)+q*int(H[1][2]!=y))
    ck('simulated_integrated_pair_error_sum',sum(E)==1)
    y=max(range(2),key=lambda j:E[j])
    ck('selected_branch_half_error',E[y]>=Q(1,2))
    # A future atom at x3 (sampled or not) shares its label with all
    # hypotheses; previous labels and selected new label are consistent.
    P=dict(D0);P[(0,0)]-=tau;P[(2,y)]=p;P[(3,0)]=p/2
    ck('final_diagonal_probabilities',sum(P.values())==1 and min(P.values())>0)
    ck('final_deterministic_support_consistent',
       any(all(h[x]==lab for x,lab in P) for h in H))
    expected=Q(0);expected_selected=Q(0)
    for tape in product(tuple(P),repeat=n):
        pm=math.prod(P[z] for z in tape);q=prob_output(tape)
        err=(1-q)*sum(w for (x,lab),w in P.items() if H[0][x]!=lab)+q*sum(
                     w for (x,lab),w in P.items() if H[1][x]!=lab)
        expected+=pm*err
        if all(z in D0 for z in tape):
            pm0=math.prod(D0[z] for z in tape)
            ck('actual_product_prefix_domination',
               pm>=pm0*(1-2*tau)**n>=pm0*Q(3,4))
            expected_selected+=pm*p*((1-q)*int(H[0][2]!=y)+q*int(H[1][2]!=y))
    ck('actual_averaged_risk_diagonal_lower',expected>=expected_selected>=Q(3,4)*p*E[y])
    ck('actual_linear_lower_floor',expected>=Q(3,128*n))
    record[f'diagonal_n{n}']=str(expected)

# Finite likelihood-ratio checks for centered positive chains, including
# a third possible predicted label (worse than either noisy support label).
p=(Q(9,10),Q(1,10))
p0={(0,0):Q(9,20),(0,1):Q(1,20),(1,0):Q(9,20),(1,2):Q(1,20)}
for flip in (0,1):
    p1=dict(p0)
    x=flip;z=1 if x==0 else 2
    p1[(x,0)],p1[(x,z)]=p1[(x,z)],p1[(x,0)]
    for y in (0,1,2,3):
        loss=sum(w for (xx,l),w in p1.items() if xx==x and y!=l)
        bayes=min(sum(w for (xx,l),w in p1.items() if xx==x and yy!=l) for yy in (0,1,2,3))
        ck('actual_multiclass_pointwise_bayes_gap',
           loss-bayes>=(Q(4,5)*Q(1,2) if y!=z else 0))
    for n in range(1,7):
        tot0=tot1=Q(0);e0=e1=Q(0)
        for tape in product(tuple(p0),repeat=n):
            m0=math.prod(p0[t] for t in tape)
            m1=math.prod(p1[t] for t in tape)
            count=sum(xx==x for xx,y in tape)
            ck('actual_data_likelihood_ratio',m1<=m0*9**count)
            tot0+=m0;tot1+=m1
            q=Q(1+sum(l for xx,l in tape)%4,5)
            if count<=n//2:
                e0+=m0*q;e1+=m1*q
        ck('exact_likelihood_training_mass',tot0==tot1==1)
        ck('exact_randomized_event_likelihood_comparison',e0>=e1/9**(n//2))
for i in range(1,100):
    a=Q(1,100);pi=(1-a)*a**(i-1)
    ck('geometric_tail_actual_ratio',a**i==pi/99)
    ck('likelihood_lower_coefficient',Q(4,5)*(Q(9,10)-Q(1,4))>=Q(1,2))

print(json.dumps({'checks':dict(sorted(checks.items())),
 'total_exact_checks':sum(checks.values()),'records':record},sort_keys=True,indent=2))
