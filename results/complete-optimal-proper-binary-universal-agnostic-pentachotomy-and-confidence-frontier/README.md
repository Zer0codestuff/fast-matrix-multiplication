# Complete optimal proper universal agnostic binary learning: expectation and confidence pentachotomies on countable domains

## 1. Statement and scope

Let X be finite or countably infinite, with the discrete sigma field, and let H be a nonempty family of total functions X -> {0,1}. A proper randomized learner sees n independent examples from an arbitrary fixed distribution P on X x {0,1}, and outputs an actual member of H. Define the nonnegative excess Z_n(P)=R_P(h_n)-inf_{h in H}R_P(h), where R is 0–1 risk. All probabilities below include the learner's independent randomization. No optimization/runtime or practical model-training guarantees are asserted.

Let C be the product-topological closure of H in {0,1}^X (compact metrizable). For g in C define
   
    kappa(g) = inf_{mu finite-support probability on H} sup_{x in X} mu{h:h(x)!=g(x)}.

An infinite Littlestone tree means a complete infinite binary witness tree with every finite path realized by H. An infinite VCL tree has at level j>=0 a block of j+1 distinct instances, with all 2^(j+1) labelings as children and every finite concatenated path realized. Infinite VCL implies infinite Littlestone. These are infinite-tree conditions, not merely unbounded finite dimensions.

**Theorem A (complete proper expected-rate pentachotomy, plus trivial case).** The following alternatives are exhaustive:

1. H consists of one function: excess is always zero.
2. H is finite with at least two functions: optimal distribution-dependent exponential rate.
3. H is infinite, C is countable, and kappa(g)=0 for all g in C: exact near-exponential regime. For each nonnegative psi(n)=o(n), a proper learner has E Z_n(P)=O_P(exp(-psi(n))) for every P. No learner has distribution-dependent exponential bounds for all P.
4. C is countable and kappa(g)>0 for some g: exact linear rate. There is a proper learner with E Z_n(P)=O(1/n) eventually for each P (the onset can depend on P), and for every learner there is a fixed P with E Z_n(P)>=c_H/n infinitely often.
5. C is uncountable and there is no infinite VCL tree: exact super-root regime. A single proper learner has E Z_n(P)=o_P(n^(-1/2)) for every P; no universal fixed faster profile s=o(n^(-1/2)) is achievable, even by improper learners.
6. There is an infinite VCL tree: a proper learner is universally consistent, but every learner fails every prescribed vanishing fixed rate on some fixed P, even allowing distribution-dependent multiplicative and sample-size constants.

Thus the five nontrivial alternatives are exponential, near-exponential, linear, super-root and arbitrarily slow. A lower against a prescribed faster profile means some fixed P violates that profile infinitely often. In particular the super-root assertion is little-o for each P, NOT one fixed little-o envelope shared across all P.

**Theorem B (full varying-confidence profile).** Fix ANY deterministic sequence 0<delta_n<=1/32 with lambda_n=log(1/delta_n)=o(n). Write q_n(P)=inf{r>=0: Pr(Z_n(P)>r)<=delta_n}. Learners may depend on the confidence schedule. Then:

* There exists a proper learner with q_n(P)=0 eventually for every P **iff C is countable and H=C**. On a nontrivial finite H its exact-zero failure probability can be O_P(exp(-c_P n)); on infinite closed countable H, each prescribed exp(-psi(n)), psi=o(n), is achievable, but not a universally distribution-dependent exponential bound.
* There exists, for EVERY positive target profile r_n (however fast), a proper learner with q_n(P)<=r_n eventually for every P **iff C is countable and every kappa(g)=0**. If H is not closed, exact zero is impossible even at a fixed deterministic-label full-support distribution.
* In the linear regime, q_n(P)=O(lambda_n/n) eventually for every P, and for every learner there is a fixed P with q_n(P)>=c_H lambda_n/n infinitely often.
* In the super-root regime, q_n(P)=o_P(sqrt(lambda_n/n)) for every P, but no fixed profile s=o(sqrt(lambda_n/n)) is universally achievable.
* In the arbitrarily-slow regime, q_n(P)->0 for every P, but no fixed vanishing profile is universally achievable.

The first two bullets describe distinct exact-zero and arbitrarily-small-positive possibilities; they are not mutually exclusive. In the first bullet the confidence level can alternatively be replaced by the stated eventual failure envelope, with a learner designed for that envelope. No simultaneous all-confidence assertion for one learner is made.

**Theorem C (structural proper-learning mechanism).** C is countable iff there is no infinite Littlestone tree. Moreover the following are equivalent:
   
    no infinite VCL tree;
    C is a countable union of closed finite-VC subsets;
    C is a countable union of arbitrary finite-VC subsets.

This closed finite-VC decomposition is what enables the remaining proper super-root rate. The estimator selects the first population-optimal stratum with exponentially reliable probability at each fixed P, obtains the local super-root bound on that stratum, and properizes at an additional O(1/n) expected or O(lambda_n/n) quantile cost without assuming the population minimizer belongs to H. The lower in the linear confidence regime uses a new fixed-P rare-component construction giving failure probability strictly larger than the prescribed, potentially exponentially small, delta_n.

**Prior scope and novelty.** Hanneke–Xu, [Universal Rates of ERM for Agnostic Learning](https://arxiv.org/abs/2506.14110), v2, COLT 2025, §6, explicitly propose optimal proper universal rates; their theorem characterizes worst ERM rather than optimal proper learning. Hanneke–Moran, [A Theory of Universal Agnostic Learning](https://arxiv.org/abs/2601.20961), current primary v1, Theorems 1–3 and 19–22, resolve the optimal unrestricted binary expected-rate classification. The earlier [proper fast-side theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/6f0a2ceb/results/complete-fast-universal-proper-agnostic-learning-maximal-agreement-closure/README.md) already establishes the uniform fractional obstruction, all proper faster-than-linear regimes, linear expected obstruction, and binary compactness criterion for countability; we credit these, not claim them new. The [unrestricted varying-confidence theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/087deff0c233a0b8b426944ecee35c2c767b3067/results/complete-high-confidence-universal-agnostic-learning-countable-labels/README.md), §1C and the lower-bound sections, supplies the lower for infinite Littlestone and infinite DSL trees at every lambda=o(n), and impossibility of exact-zero learning for an infinite Littlestone tree. For binary labels a finite pseudocube is a full Boolean cube, so binary DSL blocks are exactly VC blocks. We use only the already-established lower statements, not their constructions. Hanneke–Moran's binary arguments also contain exact-zero high-probability events; exact-zero estimation is not claimed new in their unrestricted binary setting. The new result here is the **complete optimal proper** classification including the slower two regimes, the countable closed finite-VC decomposition, the localized proper super-root expected and confidence upper, and the sharp varying-confidence linear obstruction. Related earlier ordered transductive rank decompositions concern a different online model, rather than finite ordinary VC strata for iid proper estimation. Current targeted arXiv/GitHub/2025–26 primary search found no equal-scope proper theorem.

## 2. Compactness, measurability and the finite-VC decomposition

Enumerate X as x_1,x_2,... (stop at its size if finite). A finite initial prefix cylinder [p] specifies binary values for the first k coordinates. These cylinders are a countable clopen basis. Risk is continuous on C: two classifiers matching a finite prefix have risk difference at most the mass outside it, which tends to zero uniformly as the prefix grows. Consequently inf_H R=min_C R for every P. Every finite trace of C is an actual trace of H; the same fact holds for finite paths of finite witness trees. Empirical minima on any nonempty family exist, since the finite sample risk takes only n+1 values. Choices on finite sample spaces are measurable (countably many input tuples); for the properization below we choose one fixed representative from H for each feasible finite prefix. Random output mixtures used explicitly below are finitely supported conditional on the sample.

If there is an infinite Littlestone tree, compactness realizes every infinite branch in C, and distinct branches require distinct functions. Thus C is uncountable. Conversely, in an uncountable closed subset, discard the union of all basic cylinders having countably many members. This removes only countably many members. Each nonempty basic cylinder meeting the remaining uncountable set has uncountably many remaining members, hence has two disjoint deeper cylinders differing at a coordinate. Recursive splits yield an infinite Littlestone tree with all finite paths realized in C, hence H. This is also the binary special case of the cited proper fast-side theorem.

Define a descending transfinite sequence of closed subsets D_0=C; at successor stages let

    D_(alpha+1) = D_alpha \ union{[p] : VC(D_alpha intersect [p]) is finite};

empty pieces are included. At limit stages intersect the preceding closed sets. At a strict successor step, some basis cylinder meets D_alpha yet is disjoint from D_(alpha+1). The same cylinder cannot witness a later strict step. Hence before the first uncountable ordinal the sequence stabilizes: otherwise all countably many possible witnesses would have been exhausted, or equivalently their countably many first-removal ordinal indices have countable supremum. At a countable stabilization ordinal alpha*, if D_alpha* is empty, the removed pieces D_alpha intersect [p] over alpha<alpha* are a countable cover by closed finite-VC subsets. Intersections do not lose any point first at a limit ordinal since a point absent an intersection was already absent one preceding set.

If the stable closed residual D is nonempty, every nonempty prefix cylinder within D has infinite VC dimension. Starting from the empty prefix, at level j in each current cylinder choose j+1 shattered coordinates outside the fixed prefix (a shattered set cannot include a fixed coordinate). For each of the 2^(j+1) words choose a witness in that cylinder and take its full prefix through the largest new coordinate index. Each refined cylinder still meets D. Recurse on every child. We obtain an infinite VCL tree whose every finite path occurs in C and hence H.

For the converse, suppose C has a countable cover by arbitrary finite-VC subsets. Their closures inside C preserve finite traces and therefore VC dimension, so assume the covering C_i closed. Given an infinite VCL tree, let Omega=product_{j>=0}{0,1}^{j+1} be its compact path space. Every path beta has a nonempty compact fiber C_beta in C matching all its finite tree constraints. The sets B_i={beta:C_beta intersects C_i} cover Omega. They are closed: the compatibility relation in Omega x C is closed because each finite path constraint depends only on finitely many path coordinates and finitely many C coordinates; intersect with Omega x C_i and project a compact set. By Baire, some B_i contains an entire nonempty path-prefix cylinder. At any descendant node at a sufficiently deep level inside this cylinder, every child word extends to some beta in B_i; its witness in C_i then realizes that child labeling. Thus C_i shatters arbitrarily large blocks, contradiction. This proves Theorem C, also when the cover is finite.

## 3. Selecting compact strata and a localized super-root lemma

Use the following standard finite-VC empirical process bound: for a binary class S of VC dimension d, on m iid observations with arbitrary law P,

    E sup_{h in S} |(P_m-P)ell_h| <= K sqrt((d+1)/m),
    Pr{sup > K sqrt((d+1)/m)+sqrt(z/(2m))} <= exp(-z),             (1)

with an absolute constant K, loss ell_h(x,y)=1[h(x)!=y]. The loss class has VC dimension at most d, since a shattered group of pairs must have distinct x and shattering corresponds to flipping fixed label coordinates. The expectation bound is the classical VC packing/entropy-integral bound (not the crude Sauer union bound); the second is bounded differences of the supremum. In this discrete setting the supremum is measurable. For a finite prefix A, the same class restricted to examples outside A has no larger dimension.

Assume C has a closed finite-VC cover. Enumerate its nonempty compact strata S_1,S_2,... (repeat if finite), put d_i=VC(S_i), and split n into three independent blocks of size m=floor(n/3), ignoring leftover observations. The first block selects a stratum as follows. Include the first J_m strata, where J_m is the largest j<=m with max_{i<=j}(d_i+1)<=m^(1/4); use an arbitrary fallback if no j exists. Thus J_m tends to infinity and D_m=max_{i<=J_m}(d_i+1)<=m^(1/4). Let a_i=min_{h in S_i}R_P(h) and let hat a_i be the empirical minimum on the first block. Use the smallest i with

    hat a_i <= min_{j<=J_m} hat a_j + t_m,
    t_m=4 K sqrt(D_m/m)+4 sqrt((z_n+log(16m))/(2m)).              (2)

For the confidence theorem use z_n=lambda_n; for the expectation theorem use z_n=3 log(n+1). Then t_m->0. By (1) and the union bound, all |hat a_i-a_i|<=t_m/4 except with probability at most exp(-z_n)/16. The true first optimal stratum i* exists by compact attainment of the population minimum and the cover. For every fixed P, eventually i* is included and each earlier a_i exceeds a_{i*} by more than 2t_m (finitely many fixed strictly positive gaps). On the good event i* qualifies and none of these earlier strata do: the global empirical minimum is at least a_{i*}-t_m/4, while hat a_{i*}<=a_{i*}+t_m/4, and comparison of earlier indices with i* yields a gap >t_m. Therefore selection equals i* except with probability at most exp(-z_n)/16 for all sufficiently large n, which is enough in both the expectation and confidence bounds.

We now prove a local lemma: on any fixed compact binary finite-VC stratum S, ordinary ERM hat g on the second block has

    E[R(hat g)-min_S R]=o_P(m^(-1/2)),
    q_{delta_n}(R(hat g)-min_S R)=o_P(sqrt(lambda_n/n)),          (3)

and the claims hold for any tie rule. Fix a finite prefix A. Split S into its finitely many nonempty trace cylinders on A. The cylinders with no population-minimizing element have a strictly positive risk gap by compactness, with a minimum gap over those finitely many cylinders. By (1) and bounded differences at a fixed deviation, the event that the ERM lies in such a cylinder has probability at most C_A exp(-c_A m) for all large m (zero if there are no bad cylinders). Otherwise some population minimizer g* in S matches hat g on A. Since the sample risk of hat g does not exceed that of g*, its nonnegative excess is at most

    (P-P_m)(ell_hat g-ell_g*) 
      <=2 sup_{h in S} |(P-P_m)(1[X outside A] ell_h)|.           (4)

Let tau=P_X(X outside A) and let k be the number of second-block observations outside A. Given k, the corresponding observations are iid from Q=P(.|X outside A), in their original relative order, and k is binomial(m,tau). At tau=0 or k=0 use the natural zero weighted term. The supremum on the right of (4), before its factor 2, is bounded by

    |tau-k/m| + (k/m) sup_{h in S}|(Q-Q_k)ell_h|.                 (5)

Taking expectation, the binomial variance bound and (1) with Jensen E sqrt(k)<=sqrt(m tau) bound (5) by C sqrt((d+1)tau/m). For confidence let z=lambda_n+log(32). Binomial Bernstein gives |tau-k/m|<=sqrt(2tau z/m)+2z/(3m) and k/m<=2tau+2z/m, except with probability at most 2exp(-z). Conditional on each k>0, (1) bounds the second term by C sqrt((d+1+z)k)/m except with probability exp(-z); averaging over k does not multiply this failure probability by m. Thus for an absolute C, (5) is at most

    C [sqrt((d+1+z)tau/m)+(d+1+z)/m]                            (6)

outside probability 3exp(-z). For fixed d and lambda_n>=log32 this is at most C_d[sqrt(tau lambda_n/m)+lambda_n/m]. The bad-cylinder probability is eventually <=delta_n/16 since lambda_n=o(n). For expectation its contribution is at most C_A exp(-c_A m) since excess is bounded by one. Divide the resulting expected bound by m^(-1/2), or the confidence bound by sqrt(lambda_n/n), and take the limsup as n->infinity; the result is at most a fixed C_d sqrt(tau) in either case. Let the fixed prefix A exhaust X to make tau->0. The algorithm itself never uses A or tau; (3) follows. This argument yields (6) with failure at most delta_n/4 eventually for each fixed A, which leaves enough slack for selection and properization. It avoids any log(n) factor from searching the VC class and works even for nonattainment in H.

## 4. Actual proper output and the upper bounds

The third independent block supplies only its largest observed coordinate index M (finite X is allowed). For the selected ERM hat g in C, output the fixed actual member h of H matching hat g on x_1,...,x_M. Such a representative exists by closure. Uniformly in hat g the risk debit is bounded by

    R(h)-R(hat g) <= T(M),   T(j)=P_X{index(X)>j}.               (7)

Exchangeability gives E T(M)=Pr{X_(m+1)>max(X_1,...,X_m)}<=1/(m+1), since the extra coordinate must be the unique strict maximum. For u in (0,1), the set of indices j with T(j)>u is an initial segment (possibly empty), of mass at most 1-u: at its greatest index j this is exactly 1-T(j)<1-u, and pass to a limit if necessary. Thus

    Pr{T(M)>u} <= (1-u)^m <= exp(-mu).                          (8)

Taking u=(lambda_n+log 16)/m (eventually below one) yields high-confidence debit O(lambda_n/n). Combining (2)–(8) proves the new super-root proper expected/quantile bounds. The choice of actual h is deterministic conditional on the blocks; the allowed randomization will be useful in the faster regime only.

If C is countable, enumerate its elements themselves and choose the earliest of its first m members having empirical risk within 4 sqrt((z_n+log(16m))/(2m)) of the empirical minimum over that prefix. As above, Hoeffding plus union bound selects the true first population optimum except with probability <=exp(-z_n)/8 eventually at every fixed P, for z_n=o(n); finite C can be repeated or used in full. Follow with (7) on an independent block. For z_n=3log(n+1) this gives O(1/n) expectation; for z_n=lambda_n it gives O(lambda_n/n) quantile. These expected-rate proper fast-side bounds were already obtained by the prior theorem; their stated confidence forms follow directly.

If all kappa vanish, fix for every member g of the enumeration and every n an actual finite mixture mu_(g,n) on H with worst-coordinate disagreement <=eta_n, where eta_n>0 is chosen below. Conditional on the selected g, draw an actual H member from this mixture. For every P, its expected risk difference from g is <=eta_n, even when g is not attained. For expected near-exponential rate choose eta_n=exp(-psi(n))/8 and z_n=psi(n)+log 8, making both selection and expected debit O(exp(-psi(n))); if psi oscillates no issue, since z_n=o(n). For an arbitrary positive confidence target r_n take z_n=lambda_n+log 8 and eta_n=(delta_n/8) min(r_n,1). On a correctly selected optimum the conditional expected nonnegative excess is <=eta_n, so Markov at r_n gives at most delta_n/8; adding selection failure gives q_n(P)<=r_n eventually. If H=C one can output the selected optimum directly for zero excess on the good event. Finite H instead admits exponential failure probability of excess>0 by the actual finite ERM and its finite fixed positive gaps (or zero failure if all members optimal).

Finally in every class a proper empirical minimizer is universally consistent: the excess is at most 2 sup_{h in H}|(P_n-P)ell_h|, bounded by twice empirical total variation on the countable discrete labeled space. The expectation tends to zero by truncating to any finite set of large mass, applying the finite atom variance bound, then letting the omitted mass vanish. Bounded differences gives upper deviations of order sqrt(lambda_n/n)=o(1); this proves the slow-regime confidence upper for any prescribed lambda_n=o(n). No stronger uniform rate is asserted.

## 5. The sharp confidence obstruction for nonzero kappa

Assume C countable, choose g in C with kappa=kappa(g)>0, and let L=ceil(4/kappa). In particular H is countable. For every countably supported probability nu on H,

    sup_x nu{h:h(x)!=g(x)} >= kappa,                            (9)

because nu can be approximated arbitrarily closely in total variation by finitely supported probabilities. The same applies to the conditional probability on any positive-mass subset of H. Given an arbitrary nu, start with all hypotheses surviving. While there is positive surviving mass, choose a coordinate with conditional disagreement >=kappa/2, delete the disagreeing survivors, and continue for at most L steps. At each step surviving mass falls by a factor <=1-kappa/2, so the final mass is at most exp(-2)<1/4. There is at least one selected coordinate. Let Q be uniform on the selected list of at most L coordinates, with deterministic label g (a repeated coordinate would not delete any survivors, so may be avoided). Every deleted hypothesis incurs Q-risk >=1/L. Thus

    nu{h:R_Q(h)>=1/L} >=3/4.                                  (10)

Now fix any proper randomized learner, with any dependence on the prescribed delta schedule. Put p_n=lambda_n/(64n)->0. Choose increasing integers n_i so that p_i=p_(n_i)<=1/8 and p_(i+1)<=p_i/2. If a smaller profile s=o(lambda_n/n) is proposed also require s(n_i)<lambda_(n_i)/(256 L n_i). Start with a deterministic-g-label point mass P^(0) on any x. At step i consider the learner's actual output law nu_i under n_i iid examples from P^(i-1), including randomization. Apply (10) to obtain Q_i, and put
   
    P^(i)=(1-p_i)P^(i-1)+p_i Q_i.

These laws converge in total variation to a single fixed probability P, since sum_i p_i<infinity. They have deterministic labels g, and by compact closure inf_H R_P=0. For every i the limiting law pointwise dominates both

    P >= product_{j>=i}(1-p_j) P^(i-1) >= (1-2p_i) P^(i-1),
    P >= p_i product_{j>i}(1-p_j) Q_i >= (p_i/2) Q_i.           (11)

The product inequality follows from the sum bound, and summing the pointwise inequalities and passing to the total variation limit is legitimate. In particular the event in (10), under the training law of P and the same conditional output kernel, has probability at least

    (3/4)(1-2p_i)^(n_i) >= (3/4)exp(-4n_i p_i)
                         = (3/4)delta_(n_i)^(1/16)
                         > delta_(n_i).                        (12)

Here log(1-2p)>=-4p for 0<=p<=1/8, and the final strict inequality holds at all delta<=1/32. All outputs on this event have R_P(h)>=p_i/(2L)=lambda_(n_i)/(128 L n_i). Since for every r below that threshold the tail probability exceeds delta_(n_i), the quantile is at least the threshold, and exceeds s(n_i). The proof gives a constant confidence obstruction and therefore the expected linear lower as well; the latter was known from the earlier proper fast-side theorem. Unlike a constant-probability lower alone, (12) proves the actual lambda_n/n law even for growing lambda_n.

## 6. Exhaustiveness, sharp lower profiles and exact-zero distinction

The cited unrestricted confidence theorem gives, for an infinite Littlestone tree, a fixed P defeating any fixed s=o(sqrt(lambda_n/n)) infinitely often at confidence delta_n, and for an infinite DSL tree (here equivalent to infinite VCL) a fixed P defeating any fixed vanishing s. These statements apply a fortiori to proper learners. The same source gives impossibility of universally eventual exact zero for an infinite Littlestone tree, via one fixed deterministic Bayes-realizable law. The structural equivalences of §2 place these lower statements exactly in the last two regimes of Theorems A and B. Use fixed delta=1/32 to convert the probability lower into expected-profile lower; the excess here is nonnegative. Hanneke–Moran's direct expected lower statements also already give these unrestricted alternatives. To make explicit that distribution-dependent rescalings do not evade the lower: for a proposed fixed s=o(n^(-1/2)) (or s->0 in the slow regime), first replace s by the nonincreasing upper envelope, which preserves the limiting order. Choose j(n)->infinity so slowly that b_n=j(n)s(max(1,floor(n/j(n)))) remains o(n^(-1/2)) (respectively ->0); this is possible by a diagonal selection over fixed integers j. Eventually b_n dominates every C_P s(floor(c_P n)) for fixed positive C_P,c_P, even after multiplying by any fixed confidence-to-expectation constant, because j(n) tends to infinity and s is nonincreasing. The lower applied to b_n, or to b_n plus a strictly positive still lower-order sequence when needed, defeats the proposed rescaled rate. This does not claim that a single universal little-o profile works in the super-root regime.

For the near-exponential lower, every infinite binary H has an infinite positive eluder chain: take an accumulation point in its compact closure and a sequence of distinct members converging to it, recursively selecting a witness that agrees on all prior selected coordinates but differs at a new one. This is exactly the antecedent of the previously cited proper fast-side theorem §5 (and Hanneke–Moran's binary improper likelihood lower). By that already-proven lower, no learner can achieve universally distribution-dependent exponential expected risk, even improper. Its lower is on one fixed P for all proposed exponents when consistency holds on the alternatives; if not, consistency already fails. Correspondingly, if an infinite closed countable H had exponential exact-zero failure at all P, bounded nonnegative excess would imply exponential expected risk, contradiction. For any H with two distinct classifiers, on a coordinate where they differ take two fixed noisy label laws with opposite Bayes-optimal value and both labels possible. The all-zero sample has probability at least c^n under both for some c>0; on that sample at least one law has probability >=1/2 of the wrong predicted bit (choose that law infinitely often by a pigeonhole argument). This gives an exponential lower in both expected risk and exact-zero failure (when the latter is requested). Singleton H is trivial.

If H is not closed, take g in C\H and a full-support marginal on X with deterministic g labels. Then inf_H R=0 but every h in H differs from g on a positive-mass coordinate and has positive risk. Thus for every n, Pr(Z_n>0)=1 and q_n>0 for delta_n<1, by continuity of probability on the increasing events {Z_n>r} as r down to zero. This argument does not rely on any worst-tie convention. The case H=C has kappa=0 automatically. The zero criterion and positive-profile criterion now follow using the upper bounds, the linear confidence lower (at any o(lambda_n/n) profile), and the infinite-Littlestone obstruction (at any o(sqrt(lambda_n/n)) profile). This proves all assertions.

For orientation: finite binary classes exemplify exponential. Singletons 1[x=i] on N with or without the zero function exemplify near-exponential (the class with zero included admits exact-zero confidence; without it does not). Tail indicators 1[x>i] have countable closure including zero and kappa(0)=1, hence exact linear. Thresholds on the countable dense rational interval have VC dimension one but an infinite Littlestone tree obtained by successive interval bisection; their closure is uncountable, hence the super-root regime. All binary functions on N admit an infinite VCL tree and illustrate the slow regime. The first three examples and fast-side distinctions have antecedents in the earlier cited work.

## 7. Exact controls and limitation

The companion standard-library Python fixture is deterministic and uses exact integer/rational arithmetic. It checks finite traces and finite VC strata, actual first-optimal-stratum/witness selection, proper matching representatives and tail measures, exact maximum-sample tail identities and binomial conditional decomposition, actual finite-mixture disagreement and iterative witness elimination, and the physical repeated-mixture/probability domination construction. Finite fixtures do not prove the infinite-tree, Baire, empirical-process or asymptotic claims. Read the mathematical proof independently. No hardware experiments or training benchmark are claimed.
