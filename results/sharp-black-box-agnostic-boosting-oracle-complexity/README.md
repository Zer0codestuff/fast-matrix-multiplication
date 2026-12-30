# The sharp exponential black-box frontier of agnostic boosting at fixed weak tolerance

Research manuscript, 2026-12-30. Abstract binary classification and oracle complexity only.

## Main result and model

We use the distribution-free agnostic weak-learner definition of da Cunha, Høgsgaard and Paudice, [ALT 2026, arXiv:2601.11265v1](https://arxiv.org/html/2601.11265v1), Definition 1, equation (6). A black-box weak learner W takes a finite labeled tuple and returns a binary hypothesis in a base class H. On m0 IID draws from any distribution Q on X times {-1,+1}, with probability at least 1-delta0 it returns h satisfying

    Corr_Q(h) >= gamma0 sup_{f in F} Corr_Q(f) - epsilon0.

Here F is the reference class, Corr_Q(h)=E[y h(x)], and err=(1-Corr)/2. The booster receives IID training data, parameters, black-box W, and evaluation access to its returned hypotheses, as in the actual algorithm inputs of Theorem 2 of that paper. We count oracle invocations and the ordinary additional computation, not the internal time of W. No computational assumption about the domain or reference class is made. The question in section 5 of that paper asks for a fully polynomial algorithm in all parameters with near-optimal statistical complexity.

**Theorem A (single-exponential universal compiler).** Let d=VC(H), kappa=gamma0-epsilon0>0, 0<epsilon<1, and 0<delta,delta0<1. Set alpha=epsilon/8 and T=ceil(8 log(1/alpha)/kappa^2). There is a nonadaptive bank of

    M = O( alpha^(-m0)/(1-delta0) * [n log(2+n/kappa) + log(1/delta)] )

calls to W, followed by empirical selection among T-wise votes from that bank. If

    n = O( epsilon^(-2) [d T log(2+T/epsilon) + log(1/delta)] )

with a sufficiently large absolute constant, it suffices to obtain err_D(g)<=inf_F err_D + epsilon with probability at least 1-delta. No dual VC dimension is required. The additional work is O(m0 M + n M + n T M^T), where each evaluation of a returned hypothesis costs its given evaluation time. This is a worst-case sample complexity matching the established information-theoretic dependence on d,kappa,epsilon up to logs when kappa=Theta(gamma0). For fixed weak accuracy/confidence and fixed requested error, calls and work are exp(O(m0))*poly(n), instead of n raised to an exponent growing with m0.

**Theorem B (exponential lower bound, even with arbitrary relabeling and long queries).** For arbitrarily large integer L, there is a family of finite-domain instances with exact d=2L+1, d*=L, fixed gamma0=1/2, epsilon0=1/8, delta0=1/10, m0=2^20 d, requested error epsilon=1/256 and confidence 9/10. Every generic black-box booster that uses at most 2^floor(L/4) IID labeled examples and at most 2^floor(L/16384) calls to W fails on some instance. The calls may be arbitrary labeled tuples of arbitrary lengths, not merely subsamples or relabelings of the given sample. The result holds with arbitrary computation and arbitrary output classifiers formed from the available information. The oracle in the pure black-box lower bound has only one unknown reference function up to sign, and is itself efficient given that function's unit-cost evaluator.

A second version allows an openly indexed reference bank of M_L=2^floor(L/8192) pairs of functions and unrestricted explicit access to any indexed function. A single such access may reveal its entire truth table for free; the total number of explicit touches plus weak calls is counted. The same lower bound holds. This avoids relying on the reference class simply being unnamed. It is an oracle lower bound, not a lower bound against algorithms given a concrete exploitable representation of all reference functions for free. Domain points have L bits and returned hypothesis evaluation may be provided by unit-cost oracles.

Together A and B give a tight exp(Theta(d)) worst-case black-box complexity at fixed accuracy and fixed nonzero additive weak tolerance for m0=Theta(d), with near-optimal worst-case samples in A and an exponential sample allowance in B. In particular there is no fully polynomial generic black-box solution to the ALT 2026 question under its Definition 1 and oracle interface. This is not a hardness claim about explicit structured reference classes, and not a statement about training time or hardware speed for any particular model.

## 1. The smooth bank: one fixed random collection covers all useful weak queries

Let S=((x_i,y_i))_{i=1}^n. Let f in F be any fixed comparator; choose it later with true error within epsilon/4 of the infimum. Set C={i:y_i=f(x_i)}. If |C|<alpha n, any classifier has sample error at most err_S(f)+alpha. Otherwise define the compact convex set

    K_C = { q>=0 : sum_i q_i=1, q_i=0 outside C,
                        q_i <= 1/(alpha n) for every i }.

Every q in K_C induces a realizable labeled distribution on S: even repeated observations cause no inconsistency because all its supported indices satisfy y_i=f(x_i). Consequently W on an IID m0-tuple from q has correlation at least kappa under q with probability at least 1-delta0.

Write U for the uniform distribution on the n sample indices. Pointwise on every index tuple,

    q^(m0)(i_1,...,i_m0) <= alpha^(-m0) U^(m0)(i_1,...,i_m0).

The same holds after adjoining an independent weak-learner seed; W only sees the induced examples, so events concerning its returned hypothesis can be pulled back to this index space. Thus each independent U-tuple call to W produces a hypothesis with Corr_q(h)>=kappa with probability at least p=(1-delta0) alpha^m0. Importantly, the call itself does not know q or f.

To make this valid simultaneously over all q (including q chosen after the bank is sampled), partition [0,1]^n into coordinate intervals of length at most kappa/(4n), and choose one actual feasible representative of every box meeting K_C. This existential net has at most (2+4n/kappa)^n representatives, all in K_C. Every q in K_C is within kappa/4 in L1 distance of one representative. Conditional on the entire sample, the probability of missing the good-event set at any representative in M independent calls is at most

    (2+4n/kappa)^n exp(-p M).

Take M=ceil((n log(2+4n/kappa)+log(3/delta))/p). With conditional probability at least 1-delta/3, for each q in K_C some h in the returned bank satisfies Corr_q(h)>=3kappa/4 (binary scores have absolute value at most one). The bank does not construct the net. This is an analysis of calls all sampled independently from the one observable U.

## 2. Turning the smooth bank into a short vote, with no reference-class access

On the good event, the finite-dimensional minimax theorem applied to K_C and the simplex over the finite hypothesis bank gives a convex combination v of the bank with

    inf_{q in K_C} sum_i q_i y_i v(x_i) >= 3kappa/4.

This use of minimax establishes existence only; the algorithm does not solve a numerical optimization problem or need C. If at least alpha n indices of C have y_i v(x_i)<kappa/2, the uniform distribution over those indices belongs to K_C and has average margin below kappa/2, a contradiction. Thus fewer than alpha n correct-comparator indices have such small margin.

Draw T hypotheses IID according to this mixture and take their majority vote (ties use any fixed sign). On every remaining index i of C the mean of a single signed prediction is at least kappa/2, so Hoeffding gives probability of an erroneous vote at most exp(-T kappa^2/8)<=alpha. The expected number of errors of this random vote on C is at most 2alpha n. Therefore **some actual T-tuple from the bank** has empirical error at most err_S(f)+2alpha. If K_C was empty the same statement is immediate. The algorithm enumerates all ordered T-tuples from its bank, scores each literal vote on S, and returns a minimum-error vote. In particular this is a finite search and not a hidden minimax or exact ERM oracle over F.

For completeness, the class G of all such majority votes of T members of H (not merely the data-dependent bank) has growth function Pi_G(s)<=Pi_H(s)^T. For s>=d>=1, Sauer's bound gives Pi_H(s)<=(es/d)^d; when d=0 the growth is one. The usual binary double-sample uniform deviation bound gives

    Pr[sup_{g in G} |err_S(g)-err_D(g)| > a]
       <= 4 Pi_G(2n) exp(-n a^2/8), provided n>=2/a^2.

One way to see the estimate is to use an independent ghost sample to witness at least half the discrepancy with conditional probability >=1/2 (Chebyshev); conditional on the paired observations, independently swap the two members of each pair. The difference for any fixed label pattern is a sum of independent centered variables in intervals of length at most 2/n. A two-sided Hoeffding bound and union bound over the patterns yield the displayed estimate. Standard measurability assumptions for PAC learning apply; in particular this argument is unproblematic on a countable domain. With a=epsilon/4 the sample bound in the theorem makes this probability <=delta/3. The same fixed-comparator sampling bound holds one-sided with probability >=1-delta/3, irrespective of the reference-class VC dimension.

Take a fixed f with err_D(f)<=inf_F err_D+epsilon/4 (the infimum need not be attained). On the three good events,

    err_D(g) <= err_S(g)+epsilon/4
             <= err_S(f)+2alpha+epsilon/4
             <= err_D(f)+2alpha+epsilon/2
             <= inf_F err_D + epsilon.

The net is conditional on S and proof-only; the last union bound is over actual random bank and data. A direct implementation stores the M-by-n predicted signs, then scores every T-tuple in O(nT) ordinary operations. Generating the M input tuples also costs O(m0 M) operations. The cost bound counts actual work apart from calls and hypothesis evaluations. For fixed kappa,epsilon,delta0,delta, T is constant, and M is exp(O(m0))*poly(n). In particular when m0=O(d) this gives a genuine singly exponential upper bound in d and polynomial dependence on n with constant exponent independent of d,m0,d*. This does not claim optimal dependence on all varying accuracy parameters or on the best comparator's error; the worst-case statistical comparison is the one stated in Theorem A.

## 3. A public low-VC set of local exceptions, with an approximate weak oracle

Use X={-1,+1}^L, of size N=2^L. Define P to consist of both constant functions with at most L coordinate-point exceptions (a function equals either constant sign outside a set of at most L arbitrary points of X), together with the L public functions x -> x_j. For the larger-bank construction let f_1,...,f_M be binary truth tables, F={+/-f_j:1<=j<=M}, and H=P union F. For the pure black-box construction take M=1. The signs in F are deliberately included so sup_F Corr_Q is always nonnegative.

If M<=2^floor(L/8192) and L is sufficiently large, then the VC dimension of H is exactly 2L+1, for every realization of the truth tables. Indeed P realizes every labeling on 2L+1 points by choosing the majority constant and flipping at most L points. On any 2L+2 points every balanced labeling has L+1 of each sign and is excluded by the constant-exception part. There are binom(2L+2,L+1)>=2^(L+1) such labelings; the other L+2M functions cannot supply them all. The dual VC dimension is exactly L: the L coordinate-bit functions admit all 2^L evaluation patterns as x ranges over X, and no family on a domain of N points can have dual VC dimension larger than log_2 N. These dimensions, the public class P, and the domain are the same for every set of truth tables, and can be supplied to the booster.

For any labeled tuple (including arbitrary repeated or conflicting labels), set a_x=(number of + labels at x minus number of - labels at x)/tuple_length. Then sum_x |a_x|<=1, and the empirical correlation of a hypothesis h is sum_x a_x h(x). For an empty tuple define all scores zero. Let D(a)=max_{h in P} sum_x a_x h(x) and choose a public fixed tie order.

Let I contain the L largest |a_x| (or all nonzero coordinates if fewer). Let V+ (respectively V-) be the sum of the at most L largest positive (respectively absolute negative) a_x. The best constant-exception score is max{sum a_x+2V-, -sum a_x+2V+}>=V++V->=sum_{x in I}|a_x|. Therefore

    D(a) >= sum_{x in I}|a_x|,
    sum_{x notin I} a_x^2 <= 1/(L+1).                 (1)

The last inequality follows from the maximum remaining absolute coefficient being <=1/(L+1), multiplied by the remaining L1 mass <=1.

Set gamma0=1/2, epsilon0=1/8, tau=epsilon0/2=1/16, delta0=1/10. The oracle W on the arbitrary tuple returns the maximizing public hypothesis if max_F empirical corr<=D(a)+tau; otherwise it returns a maximizing member of F, with fixed ties. Hence it is an empirical maximizer over H up to additive tau. On an IID tuple of length m0=2^20 d the double-sample VC estimate of section 2 with loss tolerance a=1/64 gives probability of any correlation deviation greater than 1/32 at most

    4 (2 e m0/d)^d exp(-m0/(8 * 64^2)) < 1/10.

Indeed e<3, the first factor inside the d-th power is <2^23, and the exponential is exp(-32d). Thus with probability >=1-delta0 the returned true correlation is >=sup_F Corr_Q -tau-2/32=sup_F Corr_Q-1/8>=gamma0 sup_F Corr_Q-epsilon0. This verifies Definition 1 for **every** distribution Q, not just the hard family below. The oracle is deterministic and has a perfectly well-defined answer on every finite tuple. With M=1 it evaluates the two signs of one function, the L coordinate functions, and a public decoy optimized by sorting the aggregated signed counts, so its work is polynomial in tuple length and L given the evaluator of that one reference function. There is no assumed complexity of W in the general lower bound.

## 4. Hard labels and an adaptive indistinguishability lemma

Use the following finite random family, which proves worst-case existence by averaging, not a distributional assumption on actual learners. All f_j(x) are independent fair signs. Pick J uniformly from {1,...,M}, independently of the tables. Draw x uniformly on X and set y=f_J(x) with probability (1+eta)/2, otherwise -f_J(x), independently given x, where eta=1/64. This is a fixed distribution once the tables and J are fixed. Its Bayes classifier is f_J in F, and

    inf_{f in F} err_D(f)= (1-eta)/2,
    Corr_D(g)=eta * N^(-1) sum_x g(x) f_J(x).

Consequently excess error <=epsilon=eta/4=1/256 requires N^(-1) sum_x g(x)f_J(x)>=1/2.

For n<=2^floor(L/4) labeled observations, sample locations are distinct except with probability at most n(n-1)/(2N). Conditional on this event and the entire observed labeled sample, J remains uniform. Conditional also on J, the table entries are still mutually independent; all non-target tables are fair, the target table is fair off the sample, and at an observed point its mean is eta times that observed label. This is just Bayes' formula for a fair sign sent through the fixed independent label-noise channel. It holds regardless of how the sample will be used to form oracle queries; unlimited unlabeled draws convey no information because the marginal is uniform and public.

**One-query estimate.** Suppose the booster has not obtained the truth table of some reference index j, and its conditional table signs are independent with means of magnitude at most eta. For a fixed signed vector a determined by information independent of that table (conditional on J if necessary), by (1), the event

    |sum_x a_x f_j(x)| > D(a)+tau

implies that |sum_{x notin I} a_x f_j(x)|>tau. The absolute mean of the tail sum is at most eta. Hoeffding using the interval lengths 2|a_x| and (1) gives

    Pr[the event] <= 2 exp(-(tau-eta)^2 (L+1)/2)
                  = 2 exp(-9(L+1)/8192).             (2)

This holds for all weighted queries, however concentrated, contradictory, or adaptively chosen: the L large coefficients have been removed by the public class rather than by a restriction on query formation. In the actual application we condition on a mock transcript as detailed next; in particular we do not condition on arbitrary negative responses from the genuine oracle.

## 5. Full adaptive lower bound with arbitrary indexed reference access

Take M=2^floor(L/8192). Give the booster the index set, independent public class P, exact d,d*, and full permission to evaluate any indexed reference function. For a stronger information model, on the first explicit evaluation request of any index, reveal that entire table at unit cost and let the booster use it without additional charges. The count of new table touches plus weak-oracle calls is at most Q=2^floor(L/16384). This model can only help an ordinary algorithm that evaluates arbitrary reference functions separately.

Fix the booster's random seed (or include its independent random tape in the following history). Define a mock weak oracle using the same D(a), tau and tie order, but examine only previously explicitly touched reference tables. If none of these exceeds D(a)+tau, return the public maximizer. Otherwise return the maximizing touched signed function. This is an analysis device, not required to be a valid weak learner. At every explicit request the mock reveals the genuine whole table, and declare a bad event if it touches J. Until that occurs, all revealed tables are independent fair non-target functions conditional on the sample and J, and the mock's entire transcript is computed from these revealed tables, public information, sample and seed. Moreover, conditional on the mock transcript and no target touch, J is uniform among untouched indices. To justify this, induct successively over queries: the next touched index is a function of existing information, and for each remaining choice of J distinct from that index the revealed table has the identical fair distribution; mock weak responses are functions of the revealed tables and require no further conditioning. Thus the chance of any target touch by Q requests is at most Q/M (equivalently, revealing non-target tables is independent of the uniformly hidden index until it is touched).

For each mock weak call made before a target touch, condition on its prior mock history and J. Every untouched table still has exactly the product conditional law in section 4, since the mock has never examined it. By (2) and a union bound, the probability that any such untouched table exceeds D(a)+tau on this query is at most 2M exp(-9(L+1)/8192). Over at most Q weak calls the probability of any such event is at most 2MQ exp(-9(L+1)/8192). If neither event nor target touch occurs, the genuine oracle gives the identical response at every call: either no reference table exceeds the threshold, or the maximizing above-threshold table is among the touched ones. Fixed ties match as well. This is an inductive coupling, not an assumption that the actual query sequence is independent of hidden functions.

At the end of the mock transcript without target touch, any output classifier computed from available information is independent of the target's unseen signs given J and the sample. Even an arbitrary rather than bounded-size output function cannot attain normalized correlation >=1/2 except with probability <=exp(-N/32): the seen coordinates contribute in absolute value at most n/N<=1/4, and the remaining uniform independent signs have normalized squared coefficients at most 1/N. Apply Hoeffding to a deviation of at least 1/4. This conclusion is made in the mock experiment without conditioning on the absence of the threshold-crossing event; the latter event is separately union bounded.

Combining distinct-sample failure, target touch, crossing, and the final correlation estimate gives joint probability of success of the genuine booster at most

    n(n-1)/(2N) + Q/M + 2MQ exp(-9(L+1)/8192) + exp(-N/32).   (3)

For the stated budgets this tends to zero as L grows: the first term is at most 2^(-L/2-1), the second at most 2^(1-L/16384), and the third at most 2^(1-15 L/16384), using exp(-s)<=2^(-s). In particular, for all sufficiently large L the expression is below 1/10. Averaging over the finite bank and target index proves some fixed valid instance has success probability below 1/10 over the independent data and booster's random seed. The weak oracle is valid on every distribution for each fixed realization by section 3.

If the booster instead defers new oracle/evaluation interactions to prediction time, charge them within Q on training plus one independent uniform test input. The same mock coupling applies, with that input as an additional independent observation of x but not of its label. Unless it is a training location (probability <=n/N), the mock prediction is independent of its unseen target sign; the expected normalized correlation of the genuine (possibly randomized) predictor is bounded above by n/N plus twice the total probability of the coupling bad events. This tends to zero. A 9/10 guarantee of normalized correlation >=1/2 would force expected normalized correlation at least (9/10)(1/2)-(1/10)=0.35, a contradiction. Thus uncharged future black-box searches are not a way around the theorem.

**Pure black-box variant.** Set M=1, forbid explicit access to the one unknown function before W returns it (the standard weak-oracle-only model of the theorem in the prior paper). The mock always returns the public maximizer. There is no target-touch term and no union over multiple tables: the second and third terms in (3) are replaced by 2Q exp(-9(L+1)/8192), while the other terms are unchanged. The oracle W itself has polynomial work relative to its own hypothesis evaluator, as noted in section 3. This proves an exponential number of *weak learner calls alone* is necessary in the generic interface, even when the learner may be queried on completely arbitrary labels and input points. In the enlarged interface with public indices, the combined calls/evaluations lower bound avoids making the same unknown-singleton assumption.

## 6. Prior-art positioning (checked 2026-12-30)

* [Revisiting Agnostic Boosting, arXiv:2503.09384v2](https://arxiv.org/html/2503.09384v2), da Cunha, Høgsgaard, Paudice and Sun (NeurIPS 2025), establishes the near-optimal worst-case information-theoretic sample dependence for this broad weak definition, with an exponential relabeling/filtering construction. That sample lower bound is not claimed here.
* [Sample-Near-Optimal Agnostic Boosting with Improved Running Time, arXiv:2601.11265v1](https://arxiv.org/html/2601.11265v1), da Cunha, Høgsgaard and Paudice (ALT 2026), Definition 1 equation (6), Theorem 2 equation (11), scans all m0-subtuples and enumerates bounded-size votes; the call bound is O(n^(m0+3)), with additional runtime n raised to an exponent depending on m0, dual VC and weak edge. Section 5 asks for fully polynomial time in all parameters alongside near-optimal statistical complexity. The efficient older comparisons cited in their section 2 impose epsilon0=O(epsilon), or permit an additive loss depending on epsilon0/gamma0. Our lower only concerns the broad fixed-tolerance oracle, and therefore does not contradict those methods. Our upper replaces universal tuple enumeration by a simultaneous smooth-density bank; the lower addresses the unavoidable fixed-tolerance exponential scale.
* [Gavinsky, JMLR 2003](https://www.jmlr.org/papers/volume4/gavinsky03a/gavinsky03a.pdf), sections 1.2, 2.1, 4 and 6, earlier smooth boosting and limits on label-preserving agnostic boosting are important predecessors; their restriction and final-error factor do not imply the oracle-call bound against arbitrary relabeling and arbitrary tuple queries above. [Kalai, Mansour and Verbin, STOC 2008, Theorem 3](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/11/2008-On_Agnostic_Boosting-and_Parity_Learning.pdf) permits an accuracy floor from the weak tolerance, rather than unrestricted removal of a fixed floor. No application of their other results is used here.
* [Optimal Parallelization of Boosting, NeurIPS 2024](https://cs.au.dk/~larsen/papers/OptimalParallelBoost.pdf) treats round/parallel-work tradeoffs in the realizable weak-to-strong model, not the fixed additive tolerance agnostic barrier. [Online Agnostic Boosting via Regret Minimization, NeurIPS 2020](https://papers.nips.cc/paper_files/paper/2020/file/07168af6cb0ef9f78dae15739dd73255-Paper.pdf), Definition 6 and section 3.1, uses an additive weak-error parameter scaled with the desired statistical error. These do not resolve the unrestricted fixed-tolerance question.
* Current direct-title, arXiv and GitHub searches for fully polynomial, fixed-tolerance, weak-oracle agnostic boosting and lower bounds found no equal-scope explicit exponential oracle lower bound or matching single-exponential compiler. This is a scoped priority check, not a claim about all other notions of learning, and not a computational-complexity claim about classes with an efficient explicit agnostic ERM.

## 7. Exact reproduction

The companion fixture uses only small finite binary tables, exact integer and rational operations, and independent direct enumeration: local-exception maxima and physical score comparisons, tail mass inequalities, exact finite conditional noisy-sign posteriors, threshold implication and bank domination, actual smooth mixture margins and majority-vote distributions, and small mock/genuine oracle transcript agreement. The proof, not small finite cases, establishes the asymptotic statements. No model training, hardware benchmark, or measured runtime improvement is claimed.

## Independent reproduction and scope note

The original manifest was checked and an independent default Python replay reproduced the recorded evidence byte-for-byte, with 527,619 exact controls. These finite checks supplement the proof. The published ALT comparison has an updated [arXiv:2601.11265v3](https://arxiv.org/html/2601.11265v3) (3 February 2026): Definition 1 Equation (6), Theorem 2 Equation (11) and Section 5 retain the precise model, previous O(n^(m0+3)) calls, and fully-polynomial open question; the [published proceedings](https://proceedings.mlr.press/v313/cunha26a.html) identify that article. The lower is specific to generic black-box weak-oracle access at fixed nonzero tolerance; it is not hardness for explicit structured classes or actual training. The upper improves the worst-case statistical-computational tradeoff, not the comparator's error-dependent fast-rate refinement.
