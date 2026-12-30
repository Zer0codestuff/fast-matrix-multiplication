# Complete fixed-slack agnostic marginal-nonuniform multiclass rate trichotomy

Independent candidate, 2026-12-30. Abstract statistical theory; no claim about computational efficiency, hardware, actual models, or actual training data. Labels are **countable discrete**, including finite alphabets. The domain is standard Borel and the concept class is parameterized by a standard Borel parameter space with jointly Borel evaluations, as in the direct multiclass predecessor. All selectors below can be taken universally measurable. The rate constants may depend on the marginal, the class, and the fixed slack, but never on the conditional label distribution. The algorithm does not know the marginal.

## 1. Statement and prior-art gate

For a joint law P of (X,Y), put μ=P_X, R_P(f)=P(f(X)≠Y), τ_*=inf_{h∈H} R_P(h). Fix 0<λ≤1. We bound expected relaxed excess

$$E R_P(A_n)-(1+λ)τ_*.$$

Recall the DS dimension: a finite set of points is DS-shattered if a finite set of projected labelings has, at every labeling and every coordinate, a distinct neighbor differing only in that coordinate. Write uDSE(H) for the largest d (possibly infinity) for which there are infinitely many blocks S_i of d points, each DS-shattered by a finite family from H whose members agree with each other on all preceding blocks (not necessarily the same labels between families). A strong sequence has block sizes i. An infinite u-eluder sequence is the d=1 case.

For every nondegenerate H (two concepts agree at some point and disagree at another):

* If there is no infinite u-eluder sequence, the optimal fixed-slack marginal-nonuniform rate is exponential.
* If there is an infinite u-eluder sequence but no strong uDSE sequence, the optimal rate is 1/n.
* If there is a strong uDSE sequence, arbitrarily slow rates are necessary.

These are the same three cases as in strict/noiseless marginal-nonuniform learning, even with arbitrarily many countable labels. In particular, if d=uDSE(H)<∞, one learner has the quantitative bound

$$E R_P(A_n)-(1+λ)τ_*\leq C\,d/(λ^2 n)+C_{\mu,H,λ}e^{-c_{\mu,H,λ}n}.$$

C is absolute. For fixed λ and finite positive d this matches the d/n lower bound up to a slack-dependent constant. We do NOT assert the sharp dependence as λ→0. If H is degenerate (each pair of distinct concepts disagrees everywhere), the positive part is identically zero once n exceeds a finite bound depending only on λ; this includes singleton classes.

Two complementary results:
* Without slack, every infinite-DS class requires arbitrarily slow rates, even if its realizable marginal-nonuniform rate is exponential. Finite DS gives the known near-root-n upper uniformly (not a claim of log-free additive agnostic PAC learning).
* For countable labels, a class with no strong uDSE sequence lies in a countable union of subclasses of a common finite DS bound. It is consequently concept-nonuniformly learnable at 1/n under strict realizability, resolving negatively the opposite-separation question of the Nov6 paper in the countable-label setting. No assertion for larger label spaces.

**Current direct primary comparators (checked Dec30 before and after the proof).** Brukhim, Hanneke, Shaeiri and Thiessen, *Marginal-Nonuniform Multiclass Learning*, Nov6, [arXiv:2611.09543v1](https://arxiv.org/html/2611.09543v1), Def.6, Thms.7/9, Appendix A.1/A.2, supplies the realizable trichotomy, distributional exhaustion and strict-realizable lower bounds. Its §4 immediately following Prop.12 asks the opposite separation; §5 explicitly leaves agnostic marginal-nonuniform multiclass rates open. Devale, Hanneke and Shaeiri, *Agnostic Marginal-Nonuniform Learning*, Nov9 [2611.12694v1](https://arxiv.org/html/2611.12694v1), Thms.4.2/5.1/5.3, establishes the binary theory incl. sharper λ-dependence, and its concluding §6 predicts bounded-label adaptation with label-count dependence using first-order learners. Our method does not assume a first-order agnostic multiclass learner; it establishes the complete countable-label fixed-slack theorem using dominated-law compactness, clean-subset posterior averaging and exponentially reliable unknown-marginal exhaustion calibration. Pabbaraju, *The Optimal Sample Complexity of Multiclass and List Learning*, Nov3 v5 [2604.24749](https://arxiv.org/html/2604.24749v5), Thm.1 and Appendix A, provides the exact one-inclusion outdegree bound used below and a near-optimal additive agnostic uniform upper (Cor.1.2). Li et al. [2608.10869v1](https://arxiv.org/abs/2608.10869) optimistic uniform multiclass bounds and 2511.12659 multiclass agnostic PAC are distinct; a Dec25 public claim of a log-free uniform optimistic bound (Zenodo 25443185) is not used or assessed here. Targeted current arXiv/GitHub/Zenodo/web searches under marginal-nonuniform+multiclass+agnostic/relaxed and uDSE found no equal-scope theorem. The results are not an efficient learner, and no practical speed is asserted.

## 2. A label-free clean-learning certificate

Use the following known result from Pabbaraju v5 Thm.1/Cor.5.1/App.A: on any finite set of distinct points W, possibly countably many labelings, the one-inclusion hypergraph of H|W admits an orientation of all its edges to one label (or no label) with maximum outdegree ≤DS(H|W). The leave-one-out predictor using this orientation errs at no more than that many held-out coordinates for every consistent labeling. In a multiset W, points repeated elsewhere in the observed training set are predicted from their observed label; the bound on the number of errors is unchanged.

Given a clean sample of size m≥2 with labels supplied by h∈H, use the first a=ceil(m/2) examples as localization anchors U and the remaining b=m-a examples as OIG training on H_{U,h} (the subclass agreeing with the observed anchor labels), predicting at a new point. Call the resulting learner L_m. On inconsistent inputs define it arbitrarily. Fix an order on the domain and orient traces on the ordered distinct points so the predictor using the second half is symmetric there, including the test point.

Define the bounded **label-free** kernel on unlabeled U of size a and W of size b+1,

$$G_m(U,W)=\frac{1}{b+1}\sup_{h\in H}DS(H_{U,h}|_W)\in[0,1].$$

Because Y is countable, the finite traces of H are countable. Presence of any specified finite labeling is analytic in the points; shattering, all fiber traces, and the finite integer-valued supremum are countable tests of these events. Thus G_m is universally measurable. The OIG selection can also be chosen universally measurably: regard an edge head as its selected label in the one-point compactification of a countable discrete alphabet, with the extra point meaning no label. Constraints for each vertex (at most d errors) are closed finite-coordinate constraints, because equality to a particular actual label is clopen. Finite satisfiability follows by orienting the finite subgraph generated by the finitely constrained vertices, using the cited bound. Countably many edges and vertices suffice. Choose successive least actual labels with an extendible orientation, or the extra point if no actual label extends, testing extendibility by the countably many finite constraints (each finite test ranges over finitely many relevant actual labels plus one wildcard). Compactness ensures the resulting choices extend. Replacing a no-label head by any output cannot increase the error. This gives a universal measurable function of trace-membership bits. In particular the learner is defined simultaneously for all laws. Standard completed-product measurability suffices throughout, and null changes under μ also remain null for every dominated law below.

For every probability law ν on X and h∈H, exchangeability of W and the physical OIG outdegree inequality give

$$E_{\nu^m} \nu\{L_m\ne h\}\le B_m(\nu):=\int G_m\,d\nu^{m+1}.\tag{1}$$

This certificate is uniform over the target, not merely a bound on each target separately.

For fixed μ, use the distributional exhaustion result of Brukhim et al. Lemma 18/Cor.20 (the d=0 case is the A.1 exhaustion argument). If no strong sequence exists, there are a finite q and finite D such that, with probability at least 3/4 over U~μ^q, for EVERY nonempty fiber H_{U,h}, the μ^{D+1}-measure of its DS-shattered (D+1)-tuples is zero. When d=uDSE is finite, D=d is available. If d=0, this condition means that every fiber has zero μ-measure disagreement. Call such U exhausted. For clarity, this exhaustion follows by contradiction: if the probability of nonexhaustion stays positive, on a positive-probability infinite iid tape there is always a positive-measure residual shattered block of the required size in some anchor fiber. It is hit eventually by the fresh disjoint test packets, and its points can be added to the anchor prefix; inductively this produces the prohibited infinite sequence. For fixed d use size d+1, and for absence of a strong sequence use the growing required sizes. Countably many fiber labels allow all relevant events to be measurable as above. Monotonicity in the number of anchor points permits the stated probability 3/4. We credit the cited exhaustion theorem, not this restatement, as established.

If one anchor q-packet is exhausted, every enlarged fiber still has the same measure-zero shattering property. For random W under μ, or any law absolutely continuous with respect to μ, the DS dimension of every such fiber trace on W is at most D almost surely. Here a union over *all fibers* is legitimate because the anchor is finite and Y countable; then a finite union over subsets of W suffices. This remains true when the exhausted anchor is chosen among finitely many packets. Thus B_m(μ)≤2D/m+C exp(-c m). The same proof holds for other laws and in particular B_m(ν)→0 for every ν whenever no strong sequence exists.

### Uniform consistency over all dominated clean laws

Fix a reference μ and a constant c_0>0. Form

$$\mathcal K=\{\nu=f\mu:0\le f\le 1/c_0,\ \int f\,d\mu=1\}.$$

Its densities form a weak-* compact set in L∞(μ), by Banach–Alaoglu and the closed inequalities tested against nonnegative L1 functions. For every fixed m, B_m is continuous on this compact set. Indeed take a μ^{m+1}-measurable representative of G_m; finite linear combinations of measurable rectangles are dense in L1(μ^{m+1}), and each rectangle integral against (fμ)^{m+1} is a product of finitely many weak-* continuous linear functionals of f. Approximation error is uniformly at most c_0^{-(m+1)} times the L1 error, since all densities are bounded. Hence continuity follows, including for representatives of universally measurable kernels.

For any η>0 the relatively open sets {B_m<η}, m≥2, cover K by pointwise convergence. A finite subcover gives a finite set of sample sizes J=J(μ,H,c_0,η), such that

$$ \forall \nu\in\mathcal K\quad \exists m\in J:\ \sup_{h\in H}E_{\nu^m}\nu\{L_m\ne h\}\le B_m(\nu)<η. \tag{2}$$

The algorithm need not know J. This is the crucial uniformity over arbitrary unknown clean-label densities. Pointwise distribution-dependent rates alone would not justify (2).

### Close clean laws

For any comparator h with τ=R_P(h)<1, the clean marginal ν_h=P_X(·|Y=h(X)) satisfies μ=(1−τ)ν_h+τν'_h. Consequently ν_h≪μ, its density is at most 1/(1−τ), and TV(ν_h,μ)≤τ. The chance of an exhausted q-anchor under ν_h^q is at least its μ^q chance minus qτ, by the elementary product-TV bound. If the μ probability is ≥1/4 and τ≤1/(16q), this is at least 3/16. Independent q-packets then give

$$ B_m(\nu_h)\le 2D/m + 2\exp(-c m/q)\tag{3}$$

with an absolute c>0 (enlarge the prefactor for m<2q). This bound is uniform over all h and all conditional label laws with that τ constraint.

## 3. Clean-subset posterior and validation (no first-order agnostic assumption)

Split the available data into independent training and validation portions of size N,V, both Θ(n), with an extra independent calibration portion reserved when d=0. For definiteness N=V=floor(n/4) and the residual divided into two nearly equal calibration groups; small n handled trivially. Let a_0=λ/32 and m_0=floor(a_0 λ V/48), with n below the threshold m_0≥2 handled trivially.

For every 2≤m≤N/4, the prior candidate of size m is indexed by a uniformly chosen m-subset of the training indices and predicts by L_m on that subset. The order of the sample is the original index order. Include also a trivial fixed classifier. The main prior block (mass 1-r) uses size m_0; the fallback block (mass r) uses each size m≥2, m≤N/4 with weight 2^{-m}, allocating unused mass to the trivial candidate. All candidate functions and prior weights are fixed after training and independent of validation. No sample-cleanliness tests are performed by the algorithm; "clean" is exclusively the comparator-dependent posterior used in the proof.

Validation uses exponentially weighted predictions, with each candidate's weight multiplied by 1−a_0 on an error, and unchanged on a correct prediction. Return the randomized predictor using the weights from a uniform validation time before its own update. For any posterior ρ on the candidates depending on training and calibration but not validation, Jensen's inequality for the weighted potential gives

$$E_{\mathrm{val}} R_P(A_n)\le (1+a_0)E_{f\sim\rho}R_P(f)+\frac{KL(\rho\|\pi)}{a_0 V}.\tag{4}$$

Indeed if p_t is the weighted mistake probability on validation observation t, the log normalizer decreases by log(1−a_0 p_t)≤−a_0 p_t. Its total log ratio is at least log(1−a_0) times the posterior average cumulative mistakes minus KL, by Jensen. Use −log(1−a_0)/a_0≤1+a_0, valid here. Independence at validation time t gives the expected risk equality. Candidate multiplicities are retained as separate indexed candidates, even when the functions coincide.

Let B be the number of training errors of a fixed h, M=N−B. Choose the posterior uniformly over m-subsets made entirely of the M clean indices, within a single chosen size/branch. If B≤N/4 and m≤N/4, the within-size relative entropy is

$$K_m=\log\frac{\binom Nm}{\binom{N-B}m}\le 3m B/N. \tag{5}$$

This follows by summing −log(1−B/(N−j))≤2B/(N−j) for 0≤j<m. More generally, if M≥c_0N/2 and m≤c_0N/4 it is at most m log(4/c_0), by the same product. The full KL adds minus the log prior mass of the selected branch and size.

Conditional on the exact binary vector marking clean observations, the clean observations are iid ν_h with their labels determined by h. A uniform m-subset of them in index order is exactly ν_h^m. This holds even conditional on events about the vector (such as B≤N/4), which must not be confused with conditioning on the observed feature values. For any candidate f,

$$R_P(f)\le τ+(1−τ)\nu_h\{f\ne h\}.\tag{6}$$

Equations (1) and (6) therefore bound the integrated posterior risk by τ+B_m(ν_h). This is an analysis of a posterior on *all* candidate index subsets. It is not a rejection procedure which would have to find clean data in practice, nor a claim of bounded computation.

## 4. Positive uDSE with no strong sequence

Use r=1/2. For the proof choose q,D as in §2 for μ (D=d for finite d), and τ_0=1/(16q). For comparator h with τ≤τ_0, P(B>N/4)≤exp(-cN) by the binomial tail. On the good event, compare in (4) to the uniform clean size-m_0 posterior in the main block. Independence, (3), (5), and E B=Nτ give

$$E R_P(A_n)\le (1+a_0)(τ+2D/m_0+2e^{-c m_0/q})
   +3m_0τ/(a_0 V)+\log 2/(a_0 V)+e^{-cN}.$$

The coefficient of τ is ≤1+λ/32+λ/16<1+λ. For all sufficiently large n, m_0≥a_0 λ V/96, giving the desired O(D/(λ²n)) bound. Because D≥1, the constant branch penalty is absorbed therein.

For comparator risks τ≥τ_0 it suffices to treat τ≤1/(1+λ), as otherwise the required upper bound is trivial. Such clean marginals are all in K with c_0=λ/(1+λ). Choose J from (2) with η=λτ_0/32. For any h, one s∈J has the uniform integrated risk certificate B_s(ν_h)<η. For n sufficiently large (uniform in conditionals), s≤c_0N/4. The event M<c_0N/2 has probability exponentially small in N, uniformly in h. On its complement compare (4) to the uniform clean size-s posterior in the fallback block. Its entire relative entropy is at most log 2+s log 2+s log(4/c_0), bounded by a constant depending on the finite subcover only. For n sufficiently large its penalty is at most λτ_0/8, and the binomial failure is at most λτ_0/8. Hence

$$E R_P(A_n)\le (1+a_0)(τ+\eta)+λτ_0/4\le (1+λ)τ.$$

No uniformity over *unbounded* conditional densities was assumed. The threshold n may depend on μ,H,λ, but not on P(Y|X) or h. Combining both regimes and taking the infimum over actual comparators gives the theorem even if the infimum is not attained. Finite initial n can be covered by the marginal-dependent exponential remainder, including the fine-grained bound for finite d. When uDSE=∞ but there is no strong sequence, D is merely marginal-dependent, giving the qualitative linear rate.

## 5. Zero uDSE: exponentially reliable calibration

The log 2/(a_0V) loss of the mixture would destroy the exponential rate for τ=0. Also the unknown μ precludes choosing a deterministic marginal-specific fallback penalty. Use the extra independent unlabeled calibration groups U_stream and W_stream, each of size Θ(n). For each 1≤q≤floor(sqrt(length(U_stream))), partition U_stream into disjoint consecutive q-packets. A packet U passes a finite test against all of W_stream if every pair of concepts agreeing on U agrees at every point of W_stream. This is a label-free countable finite-trace test, measurable as in §2.

Define β_q=P_{U~μ^q}(all fibers have zero μ-disagreement), so β_q→1. For fixed finite W define p_q(W) as the μ^q probability of the finite test. With probability one over W, p_q(W)≥β_q by Fubini, and for an infinite iid W tape the nonincreasing values p_q(W_1,...,W_s) converge to β_q almost surely: for each U that is not exhausted the positive-measure disagreement (union over countably many fibers) is hit eventually; integrate and use monotonicity. Choose the smallest q with at least half the U packets passing the finite test, or 1 if none. This rule uses no knowledge of μ.

There exists q_* finite with β_{q_*}≥3/4. Once q_* is considered, conditional on W, its independent U packet tests each succeed with probability ≥3/4. Thus it fails acceptance with probability exp(-c n/q_*). Conversely, for any fixed q≤q_* with β_q<1/4, there exists a finite s_q such that a block of s_q independent W points satisfies p_q(W_block)≤3/8 with probability at least 1/2. This follows from the asserted a.s. convergence to β_q. Partition W_stream into disjoint blocks of s_q. Unless all fail (probability exponentially small in n/s_q), monotonicity gives p_q(W_stream)≤3/8. Conditional on such W_stream, the U packet success fraction is ≥1/2 with exponentially small probability by Hoeffding. A finite union over q≤q_* proves, uniformly in label laws,

$$P( q>q_* \text{ or }\beta_q<1/4 )\le C_\mu e^{-c_\mu n}.\tag{7}$$

This uses constant-size witnesses depending on μ only in the proof of exponential error. A test whose independent packet size grew as sqrt(n) would not suffice.

For the selected q put τ_0(q)=1/(16q) and set the prior fallback mass

$$r=\tfrac12\exp(-a_0 λ V/(128q))=\tfrac12\exp(-a_0λτ_0(q)V/8).$$

On the good event (7), r≤C exp(-c_\mu n). For any τ≤τ_0(q), repeat the main-block posterior argument of §4 with D=0 and replace log 2 by −log(1−r)≤2r. The result is (1+λ)τ+C exp(-c_\mu n). For τ≥τ_0(q), use §4's fallback posterior with the compact subcover chosen at η=λ/(512q_*)=λ min_{q≤q_*}τ_0(q)/32. Its penalty now includes −log r/(a_0V)=λτ_0(q)/8+log 2/(a_0V). All remaining relative entropy is uniformly bounded because s ranges over a finite subcover. For sufficiently large n, this and the binomial failure add at most λ min_{q≤q_*}τ_0(q)/8, so the total fallback excess above τ is strictly below λτ for every such comparator (a_0τ, the η term, and ≤λτ/4 from the penalty/failure). Calibration is independent of training and validation, so conditioning on its output is legitimate. On calibration failure use the trivial risk bound 1. This proves an exponential bound with constants uniform over arbitrary conditional label laws. Taking the infimum over h again handles weak realizability and unattained agnostic optima.

## 6. Lower bounds, the degenerate endpoint, and the additive barrier

For nondegenerate H, choose two concepts agreeing at x and disagreeing at z; the equal-mass marginal on {x,z}, with deterministic labels of one or the other concept, forces expected error at least 2^{-n}/4 for one target, by the event of observing only x. On strictly realizable distributions τ_*=0, independent of λ. The 1/n lower for positive uDSE (at least some 1-uDSE sequence), the fine d/n lower for finite d, and arbitrary-slow lower for a strong sequence are exactly the strict-realizable constructions of Brukhim et al. Appendix A.3/A.4; they use deterministic actual targets and transfer without change. Thus the relaxed qualitative classification is optimal.

For a degenerate H, different hypotheses have different labels at every point. Fix any point; evaluation there injects H into countable Y, so H is countable. Each observation agrees with at most one concept; map it to that concept's identifier, or a dummy if none. This is a categorical law with probability p_h=1−R_P(h) for real identifier h. Select the most frequent real identifier (fixed tie-break and arbitrary concept if all dummy). If τ_*=1 the bound is trivial; otherwise the maximum identifier probability is attained (only finitely many probabilities exceed half the supremum). For comparator optimal error τ≤1/8, prediction of a wrong identifier requires at least n/2 nonoptimal observations, so expected excess above τ is at most 2^n τ^{ceil(n/2)}≤τ·8·(1/√2)^n for n≥2. For τ≥1/8, the categorical empirical frequency vector obeys E||\hat p−p||_2²≤1/n, including the dummy. Hence expected loss of the empirical best real identifier above τ is at most 2/√n (max norm ≤2-norm), which is at most λτ for all sufficiently large n depending only on λ. Thus the positive relaxed excess is exactly zero after a finite universal threshold for this endpoint. The zero-risk case also follows directly.

### Additive agnostic lower: infinite DS is fatal even without any eluder

The following new lower is stronger than transferring the realizable lower, since infinite DS may coexist with no infinite u-eluder. Let the DS dimension be infinite, and let r(n)→0 be any proposed rate (positive). Choose disjoint DS-shattered sets S_i of dimensions d_i arbitrarily large, with masses p_i=2^{-i} for i≥1. To obtain such disjoint sets, remove all earlier chosen points from a larger shattered set; projection of a pseudo-cube witnesses shattering of every subset. Select increasing n_i with r(n_i)≤p_i/16 and choose d_i≥4n_i. Fix μ assigning p_i/d_i to every point of S_i.

For the distribution at n_i, on S_i choose deterministic labels of a uniformly random projected labeling from a finite pseudo-cube, with one witnessing concept for each such labeling. On every other S_j assign independent label noise uniform over all K labels if Y finite; if Y is countably infinite, assign uniform noise over any M_i≥16/p_i labels. These conditional laws outside S_i do not depend on the target. For every point x of S_i, the event of no training occurrence of x has probability (1−p_i/d_i)^{n_i}≥3/4. Even conditioning on all other target labels, the missing label is uniform over at least two choices inside its actual fiber. Thus averaged learner error on S_i is ≥3p_i/8. The chosen witnessing concept has zero error there. Outside S_i, finite-label uniform noise makes the accuracy of **every** predictor identical; with countably infinite labels the learner can gain at most 1/M_i over any comparator (condition on its training and randomness). Hence expected additive regret is ≥5p_i/16 over the random target, and some fixed target witness has that regret with the same marginal μ. This gives arbitrary slow rates, even when the marginal is known, without any consistency between successive witnesses. If the class has at least two distinct concepts, a one-point marginal at a disagreement and Bernoulli biases 1/2±c/√n on the two labels gives the usual Ω(1/√n) lower. Finite DS gives the known near-root-n upper from Pabbaraju v5's agnostic theorem (one may also use the sharper two-dimension formulation there). Consequently there is no improved fixed exponent under additive marginal-nonuniform learning; no claim of resolving the remaining log factors.

## 7. Countable-label separation question

Suppose no strong uDSE sequence exists. There are a finite anchor U and a finite integer D such that every nonempty fiber H_{U,y} has DS dimension at most D. Otherwise, for every finite U and every i, some labeling y has a fiber with an i-point DS-shattered set. Start with U empty, choose such a set S_1, adjoin it to U, choose S_2 in an appropriate common-label fiber of the enlarged anchor, and repeat. This constructs a strong sequence, contradiction. This is only a one-way implication; a finite separating anchor alone need not forbid strong sequences elsewhere.

For countable labels the nonempty fibers of this fixed U are countably many and each has finite DS ≤D. To learn a strict target h in this union, enumerate the fibers once, run each fiber's exact realizable OIG learner on the first half, and aggregate on the second half with weights 2^{-j} and the fixed validation attenuation 1/2. If h is in fiber j, its candidate has expected error at most D/(m+1); comparison to the single j-th candidate in (4) (or the same potential bound with attenuation 1/2) gives O((D+j)/n), uniform in the marginal. A deterministic prediction, if desired under ordinary strict realizability, can take the most likely label at the random predictor's output distribution, with at most twice its expected risk. This proves concept-nonuniform linear learning as stated, and specifically excludes the opposite-separation example in the countable-label setting of Nov6 §4 after Prop.12. We do not change the setup to uncountable labels or assert this for a different weak concept-nonuniform realizability convention.

## 8. Exact controls

The accompanying standard-library rational fixture exercises the finite trace/OIG certificate, exhaustion tests, clean-subset multinomial identities, potential/relative entropy product inequality, disjoint pseudo-cube missing-label lower and prior-penalty guard. These are literal finite-instance checks of key proof invariants, not a proof by simulation of the infinite theorem. See replay.sh and verified.json.